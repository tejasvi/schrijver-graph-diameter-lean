import SGDiam.R3.Conj
import SGDiam.Mono.R1
import SGDiam.Mono.Thm12

/-!
# Conjecture 1 for `1 ≤ r ≤ 2` and for `r ≥ 1`, `k ≤ 3r + 4`; Section 1 on `SG(2k+1,k)` and equation (1)

`r = 1`: `D(SG(2k+2,k)) = ⌈3k/4⌉ ≤ k = D(SG(2k+1,k))` by Theorem 1.1 and `r1`. `r = 2`: `SGDiam.R3.conj1_r2`. `r ≥ 3`:
Theorem 1.2.
-/

namespace SGDiam.Mono

open SGCrit

/-- `D(SG(2k+1,k)) = k` and `D(SG(2k+1,k)) = D(SG(2k+2,k)) + ⌊k/4⌋` for every `k ≥ 1` (Section 1 of the note). -/
theorem r1 : stmt_r1 := by
  intro k hk
  have h1 : (SG (2 * k + 2) k).diam = noteFormula k := thm11_all k hk
  have h2 : (SG (2 * k + 1) k).diam = k := by
    have h3 : (SG (2 * k + 1) k).ediam = (k : ℕ∞) := le_antisymm (r1_upper hk) (r1_lower hk)
    rw [SimpleGraph.diam, h3]
    rfl
  refine ⟨h2, ?_⟩
  rw [h1, h2]
  unfold noteFormula
  omega

/-- `SG(2k+1,k)` is the cycle `C_{2k+1}` (Section 1 of the note). -/
theorem cycle : stmt_r1_cycle := fun _ hk => r1_cycle hk

/-- The comparison of equation (1) with Theorem 1.1 (Section 1 of the note). -/
theorem compare : stmt_compare := by
  intro k
  have h4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  unfold publishedFormula noteFormula
  rcases h4 with h4 | h4 | h4 | h4 <;> constructor <;> intro h <;> omega

/-- The case `r = 1`: `D(SG(2k+2,k)) ≤ D(SG(2k+1,k))` for every `k ≥ 1`. -/
theorem conj1_r1 {k : ℕ} (hk : 1 ≤ k) : (SG (2 * k + 2) k).diam ≤ (SG (2 * k + 1) k).diam := by
  rw [(r1 k hk).2]
  exact Nat.le_add_right _ _

/-- **Conjecture 1 of Ledezma, Pastine, Torres and Valencia-Pabon for `1 ≤ r ≤ 2` and for `r ≥ 1`,
`k ≤ 3r + 4`.** -/
theorem conj1_cases : stmt_conj1_cases := by
  intro k r hk hr h
  by_cases h1 : r = 1
  · subst h1
    exact conj1_r1 hk
  · by_cases h2 : r = 2
    · subst h2
      exact R3.conj1_r2 k hk
    · exact thm12 k r hk (by omega) (by omega)

end SGDiam.Mono
