import SGDiam.R3.Model
import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Walks in `SG(2k+3,k)`: merge, express, split

* `Reach L u v`: there is a walk of length `L` from `u` to `v` in `SG(2k+3,k)`.
* `merge` (Lemma 6.4 of the note): two particles at distance `2M + 1` move towards each other for `M` steps, while the
  third one moves by `±1` in every step and so by any `j` with `|j| ≤ M`, `j ≡ M (mod 2)`.
* `express` (Lemma 6.3): when two particles are at distance `1`, the third one can move by any `D` with `|D| ≤ 3L - 2`,
  `D ≡ L (mod 2)`, in `L` steps.
* `walk3` (Lemma 6.5): let `A` have particles `a, b, c` and `B` particles `a', b', c'`. If `T` has the parity of
  `a' - a`, `2T ≥ (c - b) + (c' - b')` and `3T ≥ |a' - a| + (c - b) + (c' - b')`, then there is a walk of length `T`
  from `A` to `B`: merge `b, c`, express, and undo the merge of `b', c'`.
-/

namespace SGDiam.R3

open SGCrit

/-- There is a walk of length `L` from `u` to `v` in `SG(2k+3,k)`. -/
def Reach {k : ℕ} (L : ℕ) (u v : SGVert (2 * k + 3) k) : Prop :=
  ∃ p : (SG (2 * k + 3) k).Walk u v, p.length = L

theorem Reach.refl {k : ℕ} (u : SGVert (2 * k + 3) k) : Reach 0 u u := ⟨SimpleGraph.Walk.nil, rfl⟩

theorem Reach.cons {k L : ℕ} {u w v : SGVert (2 * k + 3) k} (h : (SG (2 * k + 3) k).Adj u w) (h' : Reach L w v) :
    Reach (L + 1) u v := by
  obtain ⟨p, hp⟩ := h'
  exact ⟨SimpleGraph.Walk.cons h p, by rw [SimpleGraph.Walk.length_cons, hp]⟩

theorem Reach.trans {k L M : ℕ} {u w v : SGVert (2 * k + 3) k} (h : Reach L u w) (h' : Reach M w v) :
    Reach (L + M) u v := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  exact ⟨p.append q, by rw [SimpleGraph.Walk.length_append, hp, hq]⟩

theorem Reach.symm {k L : ℕ} {u v : SGVert (2 * k + 3) k} (h : Reach L u v) : Reach L v u := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, by rw [SimpleGraph.Walk.length_reverse, hp]⟩

/-- **Merge** (Lemma 6.4 of the note). The particles `b` and `c = b + 2M + 1` move towards each other for `M` steps;
meanwhile `a` moves by `j`, where `|j| ≤ M` and `j ≡ M (mod 2)`. -/
theorem merge {k : ℕ} (hk : 1 ≤ k) : ∀ (M : ℕ) {u v : SGVert (2 * k + 3) k} {a b c j : ℤ}, IsP u a b c →
    c = b + 2 * (M : ℤ) + 1 → -(M : ℤ) ≤ j → j ≤ M → (j - M) % 2 = 0 →
    IsP v (a + j) (b + M) (b + M + 1) → Reach M u v
  | 0, u, v, a, b, c, j, hu, hc, h1, h2, _, hv => by
    have he : u = v := hu.unique (hv.congr (by omega) (by omega) (by omega))
    subst he
    exact Reach.refl u
  | M + 1, u, v, a, b, c, j, hu, hc, h1, h2, h3, hv => by
    obtain ⟨t1, t2, t3, t4, t5⟩ := hu.tri
    obtain ⟨e, he, he1, he2⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ -(M : ℤ) ≤ j - e ∧ j - e ≤ M := by
      by_cases hj : 0 ≤ j
      · exact ⟨1, Or.inl rfl, by omega, by omega⟩
      · exact ⟨-1, Or.inr rfl, by omega, by omega⟩
    obtain ⟨w, hw⟩ := exists_isP (k := k) (a := a + e) (b := b + 1) (c := c - 1)
      ⟨by omega, by omega, by omega, by omega, by omega⟩
    refine Reach.cons (adj_step hk hu hw (by omega) (by omega) (by omega)) ?_
    exact merge hk M hw (by omega) he1 he2 (by omega) (hv.congr (by omega) (by omega) (by omega))

/-- **Express** (Lemma 6.3 of the note). When two particles are at distance `1`, the third one can move by any `D`
with `|D| ≤ 3L - 2` and `D ≡ L (mod 2)` in `L ≥ 1` steps, and the pair can be placed anywhere. -/
theorem express {k : ℕ} (hk : 1 ≤ k) : ∀ (L : ℕ) {u v : SGVert (2 * k + 3) k} {q m m' D : ℤ}, 1 ≤ L →
    IsP u q m (m + 1) → IsP v (q + D) m' (m' + 1) → -(3 * (L : ℤ) - 2) ≤ D → D ≤ 3 * (L : ℤ) - 2 →
    (D - L) % 2 = 0 → Reach L u v
  | 0, _, _, _, _, _, _, h, _, _, _, _, _ => absurd h (by omega)
  | L + 1, u, v, q, m, m', D, _, hu, hv, h1, h2, h3 => by
    by_cases hL : L = 0
    · subst hL
      refine Reach.cons ?_ (Reach.refl v)
      have hD : D = 1 ∨ D = -1 := by omega
      rcases hD with rfl | rfl
      · exact adj_lump1 hk hu hv
      · exact (adj_lump1 hk hv (hu.congr (by omega) rfl rfl)).symm
    · by_cases hD3 : 3 ≤ D
      · obtain ⟨w, hw⟩ := exists_isP (k := k) (a := q + 3) (b := q + (2 * k + 3) + 1) (c := q + (2 * k + 3) + 1 + 1)
          ⟨by omega, by omega, by omega, by omega, by omega⟩
        exact Reach.cons (adj_lump3 hk hu hw) (express hk L (D := D - 3) (by omega) hw
          (hv.congr (by omega) rfl rfl) (by omega) (by omega) (by omega))
      · by_cases hD3' : D ≤ -3
        · obtain ⟨w, hw⟩ := exists_isP (k := k) (a := q - 3) (b := q - 2) (c := q - 2 + 1)
            ⟨by omega, by omega, by omega, by omega, by omega⟩
          exact Reach.cons (adj_lump3' hk hu hw) (express hk L (D := D + 3) (by omega) hw
            (hv.congr (by omega) rfl rfl) (by omega) (by omega) (by omega))
        · by_cases hD0 : 0 ≤ D
          · obtain ⟨w, hw⟩ := exists_isP (k := k) (a := q + 1) (b := q + 2) (c := q + 2 + 1)
              ⟨by omega, by omega, by omega, by omega, by omega⟩
            exact Reach.cons (adj_lump1 hk hu hw) (express hk L (D := D - 1) (by omega) hw
              (hv.congr (by omega) rfl rfl) (by omega) (by omega) (by omega))
          · obtain ⟨w, hw⟩ := exists_isP (k := k) (a := q - 1) (b := q) (c := q + 1)
              ⟨by omega, by omega, by omega, by omega, by omega⟩
            exact Reach.cons (adj_lump1 hk hw (hu.congr (by omega) rfl rfl)).symm (express hk L (D := D + 1)
              (by omega) hw (hv.congr (by omega) rfl rfl) (by omega) (by omega) (by omega))

/-- A displacement `X` with `|X| ≤ M + K` splits off a part `j` with `|j| ≤ M`, `j ≡ M (mod 2)`, leaving at most `K`. -/
theorem split_step {X M K : ℤ} (hM : 0 ≤ M) (hK : 1 ≤ K) (h1 : -(M + K) ≤ X) (h2 : X ≤ M + K) :
    ∃ j, -M ≤ j ∧ j ≤ M ∧ (j - M) % 2 = 0 ∧ -K ≤ X - j ∧ X - j ≤ K := by
  by_cases h3 : M ≤ X
  · exact ⟨M, by omega, by omega, by omega, by omega, by omega⟩
  · by_cases h4 : X ≤ -M
    · exact ⟨-M, by omega, by omega, by omega, by omega, by omega⟩
    · by_cases h5 : (X - M) % 2 = 0
      · exact ⟨X, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨X + 1, by omega, by omega, by omega, by omega, by omega⟩

/-- **The walk** (Lemma 6.5 of the note). Let `A` have particles `a, b, c` and `B` particles `a', b', c'`. If `T` has
the parity of `a' - a`, `2T ≥ (c - b) + (c' - b')` and `3T ≥ |a' - a| + (c - b) + (c' - b')`, then there is a walk of
length `T` from `A` to `B`. -/
theorem walk3 {k : ℕ} (hk : 1 ≤ k) {A B : SGVert (2 * k + 3) k} {a b c a' b' c' : ℤ} (T : ℕ) (hA : IsP A a b c)
    (hB : IsP B a' b' c') (h1 : (c - b) + (c' - b') ≤ 2 * (T : ℤ))
    (h2 : (a' - a) + (c - b) + (c' - b') ≤ 3 * (T : ℤ)) (h2' : (a - a') + (c - b) + (c' - b') ≤ 3 * (T : ℤ))
    (h3 : (a' - a - T) % 2 = 0) : Reach T A B := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := hA.tri
  obtain ⟨r1, r2, r3, r4, r5⟩ := hB.tri
  obtain ⟨M, hM⟩ : ∃ M : ℕ, c = b + 2 * (M : ℤ) + 1 := ⟨((c - b - 1) / 2).toNat, by omega⟩
  obtain ⟨S, hS⟩ : ∃ S : ℕ, c' = b' + 2 * (S : ℤ) + 1 := ⟨((c' - b' - 1) / 2).toNat, by omega⟩
  obtain ⟨L, hL1, hL⟩ : ∃ L : ℕ, 1 ≤ L ∧ T = M + L + S := ⟨T - M - S, by omega, by omega⟩
  obtain ⟨j1, p1, p2, p3, p4, p5⟩ := split_step (X := a' - a) (M := M) (K := S + (3 * (L : ℤ) - 2)) (by omega)
    (by omega) (by omega) (by omega)
  obtain ⟨j2, q1, q2, q3, q4, q5⟩ := split_step (X := a' - a - j1) (M := S) (K := 3 * (L : ℤ) - 2) (by omega)
    (by omega) (by omega) (by omega)
  obtain ⟨u1, hu1⟩ := exists_isP (k := k) (a := a + j1) (b := b + M) (c := b + M + 1)
    ⟨by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨u2, hu2⟩ := exists_isP (k := k) (a := a' + -j2) (b := b' + S) (c := b' + S + 1)
    ⟨by omega, by omega, by omega, by omega, by omega⟩
  have w1 : Reach M A u1 := merge hk M hA hM p1 p2 p3 hu1
  have w2 : Reach S B u2 := merge hk S hB hS (by omega) (by omega) (by omega) hu2
  have w3 : Reach L u1 u2 := express hk L (D := a' - a - j1 - j2) hL1 hu1 (hu2.congr (by omega) rfl rfl) q4 q5
    (by omega)
  subst hL
  exact (w1.trans w3).trans w2.symm

end SGDiam.R3
