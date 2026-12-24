import SGDiam.Mono.Conn
import SGDiam.SpecLower
import Mathlib.Tactic.Ring

/-!
# Proposition 4.1 of the note, by counting

Let `n = 2k + r`, let `u` be a vertex of `SG(n,k)`, and let `w, w'` be consecutive vertices of a walk that starts at
`u`. Since `w` and `w'` are disjoint, `|u ∩ w| + |u ∩ w'| ≤ k`; since only `r` elements lie outside `w ∪ w'`,
`|u ∩ w| + |u ∩ w'| ≥ k - r` (`both_step`). So for the end `v` of a walk of length `L` from `u` (`walk_counts`)

* `k ≤ |u ∩ v| + m r` if `L = 2m`, and `|u ∩ v| ≤ m r` if `L = 2m + 1`.

With `q = ⌈(k-1)/r⌉` and `|u ∩ v| = ⌊(q-1)/2⌋ r + 1` no `L ≤ q` satisfies this, so `d(u,v) ≥ q + 1` (`prop41`).
-/

namespace SGDiam.Mono

open SGCrit

/-- Two consecutive vertices `w, w'` of a walk: `k - r ≤ |u ∩ w| + |u ∩ w'| ≤ k`, where `n = 2k + r`. -/
theorem both_step {n k : ℕ} (u : SGVert n k) {w w' : SGVert n k} (h : (SG n k).Adj w w') :
    cnt (Both u.1 w.1) + cnt (Both u.1 w'.1) ≤ k ∧
      3 * k ≤ n + (cnt (Both u.1 w.1) + cnt (Both u.1 w'.1)) := by
  have hd : ∀ i, i ∈ w.1 → i ∉ w'.1 := fun i hi => Finset.disjoint_left.mp h.2 hi
  have h1 : cnt (fun i => Both u.1 w.1 i ∨ Both u.1 w'.1 i) = cnt (Both u.1 w.1) + cnt (Both u.1 w'.1) :=
    cnt_or (fun _ => Iff.rfl) (fun i e1 e2 => hd i e1.2 e2.2)
  have h2 : cnt (fun i => Both u.1 w.1 i ∨ Both u.1 w'.1 i) ≤ cnt (fun i => i ∈ u.1) :=
    cnt_mono fun i hi => hi.elim (fun e => e.1) (fun e => e.1)
  have h3 : cnt (fun i => i ∈ u.1) ≤ cnt (fun i => Both u.1 w.1 i ∨ Both u.1 w'.1 i) + cnt (Out w.1 w'.1) := by
    refine cnt_le_or fun i hi => ?_
    by_cases a1 : i ∈ w.1
    · exact Or.inl (Or.inl ⟨hi, a1⟩)
    · by_cases a2 : i ∈ w'.1
      · exact Or.inl (Or.inr ⟨hi, a2⟩)
      · exact Or.inr ⟨a1, a2⟩
  have h4 := cnt_out w.1 w'.1
  have h5 := cnt_both_of_adj h
  have h6 := cnt_mem u.1
  have c1 := u.2.1
  have c2 := w.2.1
  have c3 := w'.2.1
  omega

/-- Bounds for `|u ∩ v|` at the end `v` of a walk of length `2m` or `2m + 1` from `w`, if `k ≤ |u ∩ w| + j r` or if
`|u ∩ w| ≤ j r`. -/
theorem walk_counts {n k r : ℕ} (hn : n = 2 * k + r) (u : SGVert n k) {w v : SGVert n k} (p : (SG n k).Walk w v) :
    ∀ j : ℕ, (k ≤ cnt (Both u.1 w.1) + j * r →
        (∀ m, p.length = 2 * m → k ≤ cnt (Both u.1 v.1) + (j + m) * r) ∧
        (∀ m, p.length = 2 * m + 1 → cnt (Both u.1 v.1) ≤ (j + m) * r)) ∧
      (cnt (Both u.1 w.1) ≤ j * r →
        (∀ m, p.length = 2 * m → cnt (Both u.1 v.1) ≤ (j + m) * r) ∧
        (∀ m, p.length = 2 * m + 1 → k ≤ cnt (Both u.1 v.1) + (j + m + 1) * r)) := by
  induction p with
  | nil =>
    intro j
    refine ⟨fun h => ⟨fun m hm => ?_, fun m hm => ?_⟩, fun h => ⟨fun m hm => ?_, fun m hm => ?_⟩⟩
    · rw [SimpleGraph.Walk.length_nil] at hm
      obtain rfl : m = 0 := by omega
      exact h
    · rw [SimpleGraph.Walk.length_nil] at hm
      omega
    · rw [SimpleGraph.Walk.length_nil] at hm
      obtain rfl : m = 0 := by omega
      exact h
    · rw [SimpleGraph.Walk.length_nil] at hm
      omega
  | cons h p ih =>
    intro j
    obtain ⟨s1, s2⟩ := both_step u h
    constructor
    · intro hE
      obtain ⟨o1, o2⟩ := (ih j).2 (by omega)
      refine ⟨fun m hm => ?_, fun m hm => ?_⟩
      · rw [SimpleGraph.Walk.length_cons] at hm
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        exact o2 m' (by omega)
      · rw [SimpleGraph.Walk.length_cons] at hm
        exact o1 m (by omega)
    · intro hO
      have hr : (j + 1) * r = j * r + r := by ring
      obtain ⟨e1, e2⟩ := (ih (j + 1)).1 (by omega)
      refine ⟨fun m hm => ?_, fun m hm => ?_⟩
      · rw [SimpleGraph.Walk.length_cons] at hm
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have h1 := e2 m' (by omega)
        rwa [show j + 1 + m' = j + (m' + 1) by omega] at h1
      · rw [SimpleGraph.Walk.length_cons] at hm
        have h1 := e1 m (by omega)
        rwa [show j + 1 + m = j + m + 1 by omega] at h1

/-- **Proposition 4.1 of the note**: `D(SG(2k+r,k)) ≥ ⌈(k-1)/r⌉ + 1` for `k ≥ 2` and `r ≥ 1`. -/
theorem prop41 : stmt_prop41 := by
  intro k r hk hr
  obtain ⟨q, hq⟩ : ∃ q, q = (k + r - 2) / r := ⟨_, rfl⟩
  rw [← hq]
  have hq1 : 1 ≤ q := by
    rw [hq]
    exact Nat.div_pos (by omega) (by omega)
  have hq2 : q * r ≤ k + r - 2 := by
    rw [hq]
    exact Nat.div_mul_le_self _ _
  -- `q - 1 = ⌊(q-1)/2⌋ + ⌊q/2⌋`
  obtain ⟨a, ha⟩ : ∃ a, a = (q - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = q / 2 := ⟨_, rfl⟩
  have hab : q = a + b + 1 := by omega
  have hr1 : q * r = a * r + b * r + r := by
    rw [hab]
    ring
  obtain ⟨u, v, huv⟩ := exists_pair (n := 2 * k + r) (k := k) (s := a * r + 1) (by omega) (by omega)
  have hmain : ((q + 1 : ℕ) : ℕ∞) ≤ (SG (2 * k + r) k).ediam := by
    refine le_trans ?_ (SimpleGraph.edist_le_ediam (u := u) (v := v))
    by_contra hlt
    have h1 : (SG (2 * k + r) k).edist u v ≤ (q : ℕ∞) := by
      refine Order.le_of_lt_add_one ?_
      have h2 := not_le.mp hlt
      rwa [Nat.cast_add, Nat.cast_one] at h2
    obtain ⟨p, hp⟩ := exists_short h1
    obtain ⟨e, o⟩ := (walk_counts rfl u p 0).1 (by rw [cnt_both_self]; omega)
    rw [huv] at e o
    rcases Nat.even_or_odd' p.length with ⟨m, hm | hm⟩
    · have h2 := e m hm
      have h3 : (0 + m) * r ≤ b * r := Nat.mul_le_mul_right r (by omega)
      omega
    · have h2 := o m hm
      have h3 : (0 + m) * r ≤ a * r := Nat.mul_le_mul_right r (by omega)
      omega
  have h4 := ENat.toNat_le_toNat hmain (ediam_ne_top (by omega) r)
  exact h4

end SGDiam.Mono
