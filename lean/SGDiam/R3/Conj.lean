import SGDiam.R3.Bound
import SGDiam.DrumIso
import Mathlib.Tactic.IntervalCases

/-!
# The case `r = 2` of Conjecture 1: `D(SG(2k+3,k)) ≤ D(SG(2k+2,k))` for every `k ≥ 1`

The second part of Theorem 1.3 of the note: by Theorem 1.1, `D(SG(2k+2,k)) = ⌈3k/4⌉`, and `⌊2k/3⌋ + 1 ≤ ⌈3k/4⌉` for
every `k ≥ 1`.
-/

namespace SGDiam.R3

open SGCrit

/-- `⌊2k/3⌋ + 1 ≤ ⌈3k/4⌉` for `k ≥ 1`. -/
theorem bound_le {k : ℕ} (hk : 1 ≤ k) : 2 * k / 3 + 1 ≤ (3 * k + 3) / 4 := by
  by_cases h : k ≤ 11
  · interval_cases k <;> omega
  · omega

/-- `D(SG(2k+3,k)) ≤ ⌊2k/3⌋ + 1`, with Mathlib's `SimpleGraph.diam`. -/
theorem diam_r3_le {k : ℕ} (hk : 1 ≤ k) : (SG (2 * k + 3) k).diam ≤ 2 * k / 3 + 1 :=
  ENat.toNat_le_of_le_natCast (r3_bound k hk)

/-- **Theorem 1.3 of the note, second part**: the case `r = 2` of Conjecture 1 of Ledezma, Pastine, Torres and
Valencia-Pabon, for every `k ≥ 1`. -/
theorem conj1_r2 : stmt_conj1_r2 := by
  intro k hk
  have h2 : (SG (2 * k + 2) k).diam = noteFormula k := thm11_all k hk
  rw [h2]
  exact (diam_r3_le hk).trans (bound_le hk)

end SGDiam.R3
