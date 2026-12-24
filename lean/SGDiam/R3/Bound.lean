import SGDiam.R3.Walk
import SGDiam.SpecR3

/-!
# `D(SG(2k+3,k)) ≤ ⌊2k/3⌋ + 1` (Lemma 6.6 and the first part of Theorem 1.3 of the note)

Let `n = 2k + 3` and `T = ⌊n/3⌋ = ⌊2k/3⌋ + 1`, and let `A ≠ B` be vertices. Of the six gaps of `A` and `B` (each
opposite to one particle) take the smallest one; by symmetry it is a gap `G` of `A`, opposite the particle `a`.

* If `G < T` or `n < 3T + 2` (`core`): the particle `a` lies between two consecutive particles `b₀, b₁` of `B`, whose
  distance is odd, so exactly one of the distances `a - b₀`, `b₁ - a` has the parity of `T`. The walk `walk3` from `a`
  to that particle has length `T`, unless the gap opposite it is too long, or `n = 3T + 2` and `a` is a particle of `B`
  opposite another gap `G`; then a walk of length `T - 1` works.
* If `G = T` and `n = 3T + 2` (`equal_gaps`): the gaps of both vertices are `T, T, T + 2`, so `B` is a rotation of
  `A`, and one of the pairs of particles opposite a gap `T` gives a walk of length `T`.
-/

namespace SGDiam.R3

open SGCrit

/-- The anchors: `c - b` is at most every gap of `B`, and `a` lies between the particles `b₀` and `b₁` of `B`. -/
theorem core {k T : ℕ} (hk : 1 ≤ k) (hT : 3 * T ≤ 2 * k + 3) (hT' : 2 * k + 3 ≤ 3 * T + 2)
    {A B : SGVert (2 * k + 3) k} {a b c b0 b1 b2 : ℤ} (hA : IsP A a b c) (hB : IsP B b0 b1 b2) (h0 : b0 ≤ a)
    (h1 : a < b1) (g0 : c - b ≤ b1 - b0) (g1 : c - b ≤ b2 - b1) (g2 : c - b ≤ b0 + (2 * k + 3) - b2)
    (hG : c - b < T ∨ 2 * k + 3 < 3 * T + 2) : ∃ L : ℕ, L ≤ T ∧ Reach L A B := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := hA.tri
  obtain ⟨r1, r2, r3, r4, r5⟩ := hB.tri
  have hB' := hB.rot
  by_cases hp : (b0 - a - (T : ℤ)) % 2 = 0
  · by_cases hg : (c - b) + (b2 - b1) ≤ 2 * (T : ℤ)
    · exact ⟨T, le_rfl, walk3 hk T hA hB hg (by omega) (by omega) hp⟩
    · exact ⟨T - 1, by omega, walk3 hk (T - 1) hA hB' (by omega) (by omega) (by omega) (by omega)⟩
  · by_cases hs : a = b0 ∧ b2 - b1 = c - b ∧ 2 * k + 3 = 3 * T + 2
    · obtain ⟨e1, e2, e3⟩ := hs
      exact ⟨T - 1, by omega, walk3 hk (T - 1) hA hB (by omega) (by omega) (by omega) (by omega)⟩
    · by_cases hg : (c - b) + (b0 + (2 * k + 3) - b2) ≤ 2 * (T : ℤ)
      · exact ⟨T, le_rfl, walk3 hk T hA hB' hg (by omega) (by omega) (by omega)⟩
      · exact ⟨T - 1, by omega, walk3 hk (T - 1) hA hB (by omega) (by omega) (by omega) (by omega)⟩

/-- If `n = 3T + 2` and all gaps are at least `T`, then the particles are `x, x + T, x + 2T` for some `x`. -/
theorem normal_form {k T : ℕ} (hn : 2 * k + 3 = 3 * T + 2) {A : SGVert (2 * k + 3) k} {a b c : ℤ} (h : IsP A a b c)
    (g0 : (T : ℤ) ≤ b - a) (g1 : (T : ℤ) ≤ c - b) (g2 : (T : ℤ) ≤ a + (2 * k + 3) - c) :
    ∃ x : ℤ, IsP A x (x + T) (x + 2 * T) := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := h.tri
  by_cases h1 : b - a = T
  · by_cases h2 : c - b = T
    · exact ⟨a, h.congr rfl (by omega) (by omega)⟩
    · exact ⟨c, h.rot.rot.congr rfl (by omega) (by omega)⟩
  · exact ⟨b, h.rot.congr rfl (by omega) (by omega)⟩

/-- The case `n = 3T + 2` in which all gaps of `A` and `B` are at least `T`. -/
theorem equal_gaps {k T : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 3 = 3 * T + 2) {A B : SGVert (2 * k + 3) k} {x y : ℤ}
    (hA : IsP A x (x + T) (x + 2 * T)) (hB : IsP B y (y + T) (y + 2 * T)) (hne : A ≠ B) : Reach T A B := by
  obtain ⟨D, hD, d1, d2⟩ := exists_shift k y x
  have hB1 := hB.shift hD
  -- a lift of `B` whose displacement is odd and at most `3T` in absolute value
  obtain ⟨z, hz, z1, z2, z3⟩ : ∃ z : ℤ, IsP B z (z + T) (z + 2 * T) ∧ (z - x) % 2 = 1 ∧ z - x ≤ 3 * T ∧
      x - z ≤ 3 * T := by
    by_cases h : (y + D - x) % 2 = 1
    · exact ⟨y + D, hB1.congr rfl (by omega) (by omega), h, by omega, by omega⟩
    · have h0 : y + D ≠ x := fun e => hne (hA.unique (hB1.congr e (by omega) (by omega)))
      exact ⟨y + D + (2 * k + 3), hB1.rot.rot.rot.congr rfl (by omega) (by omega), by omega, by omega, by omega⟩
  by_cases h1 : z - x ≤ T
  · by_cases h2 : x - z ≤ T
    · exact walk3 hk T hA hz (by omega) (by omega) (by omega) (by omega)
    · exact walk3 hk T hA hz.rot.rot (by omega) (by omega) (by omega) (by omega)
  · exact walk3 hk T hA.rot.rot hz (by omega) (by omega) (by omega) (by omega)

/-- The particles can be listed so that the gap between the second and the third is the smallest. -/
theorem exists_min {k : ℕ} (A : SGVert (2 * k + 3) k) :
    ∃ a b c, IsP A a b c ∧ c - b ≤ b - a ∧ c - b ≤ a + (2 * k + 3) - c := by
  obtain ⟨a, b, c, h⟩ := exists_tri A
  by_cases h1 : c - b ≤ b - a ∧ c - b ≤ a + (2 * k + 3) - c
  · exact ⟨a, b, c, h, h1.1, h1.2⟩
  · by_cases h2 : a + (2 * k + 3) - c ≤ c - b ∧ a + (2 * k + 3) - c ≤ b - a
    · exact ⟨b, c, a + (2 * k + 3), h.rot, by omega, by omega⟩
    · exact ⟨c, a + (2 * k + 3), b + (2 * k + 3), h.rot.rot, by omega, by omega⟩

/-- The particles can be listed so that `t` lies between the first and the second; a lower bound for the three gaps is
kept. -/
theorem locate {k : ℕ} {B : SGVert (2 * k + 3) k} {x y z : ℤ} (hB : IsP B x y z) (t G : ℤ) (g0 : G ≤ y - x)
    (g1 : G ≤ z - y) (g2 : G ≤ x + (2 * k + 3) - z) : ∃ b0 b1 b2, IsP B b0 b1 b2 ∧ b0 ≤ t ∧ t < b1 ∧
      G ≤ b1 - b0 ∧ G ≤ b2 - b1 ∧ G ≤ b0 + (2 * k + 3) - b2 := by
  obtain ⟨D, hD, h1, h2⟩ := exists_shift k x t
  have h := hB.shift hD
  by_cases h3 : t < y + D
  · exact ⟨_, _, _, h, h1, h3, by omega, by omega, by omega⟩
  · by_cases h4 : t < z + D
    · exact ⟨_, _, _, h.rot, by omega, h4, by omega, by omega, by omega⟩
    · exact ⟨_, _, _, h.rot.rot, by omega, by omega, by omega, by omega, by omega⟩

/-- Lemma 6.6 of the note: two different vertices are joined by a walk of length at most `⌊n/3⌋`, `n = 2k + 3`. -/
theorem exists_walk {k : ℕ} (hk : 1 ≤ k) {A B : SGVert (2 * k + 3) k} (hne : A ≠ B) :
    ∃ L : ℕ, L ≤ (2 * k + 3) / 3 ∧ Reach L A B := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = (2 * k + 3) / 3 := ⟨_, rfl⟩
  rw [← hT]
  obtain ⟨a, b, c, hA, a1, a2⟩ := exists_min A
  obtain ⟨x, y, z, hB, b1, b2⟩ := exists_min B
  by_cases heq : (T : ℤ) ≤ c - b ∧ (T : ℤ) ≤ z - y ∧ 2 * k + 3 = 3 * T + 2
  · obtain ⟨e1, e2, e3⟩ := heq
    obtain ⟨x', hx'⟩ := normal_form e3 hA (by omega) e1 (by omega)
    obtain ⟨y', hy'⟩ := normal_form e3 hB (by omega) e2 (by omega)
    exact ⟨T, le_rfl, equal_gaps hk e3 hx' hy' hne⟩
  · rcases le_total (c - b) (z - y) with h | h
    · obtain ⟨b0, b1', b2', hB', t1, t2, g0, g1, g2⟩ := locate hB a (c - b) (by omega) (by omega) (by omega)
      exact core (T := T) hk (by omega) (by omega) hA hB' t1 t2 g0 g1 g2 (by omega)
    · obtain ⟨b0, b1', b2', hA', t1, t2, g0, g1, g2⟩ := locate hA x (z - y) (by omega) (by omega) (by omega)
      obtain ⟨L, hL, hw⟩ := core (T := T) hk (by omega) (by omega) hB hA' t1 t2 g0 g1 g2 (by omega)
      exact ⟨L, hL, hw.symm⟩

/-- **Theorem 1.3 of the note, first part**: `D(SG(2k+3,k)) ≤ ⌊2k/3⌋ + 1` for every `k ≥ 1`. -/
theorem r3_bound : stmt_r3_bound := by
  intro k hk
  rw [SimpleGraph.ediam_le_iff]
  intro A B
  by_cases hne : A = B
  · subst hne
    rw [SimpleGraph.edist_self]
    exact zero_le
  · obtain ⟨L, hL, p, hp⟩ := exists_walk hk hne
    refine (SimpleGraph.edist_le p).trans ?_
    rw [hp]
    have h : L ≤ 2 * k / 3 + 1 := by omega
    exact_mod_cast h

end SGDiam.R3
