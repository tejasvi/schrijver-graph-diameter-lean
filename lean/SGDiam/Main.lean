import SGDiam.Big
import Mathlib.Tactic.IntervalCases

/-!
# The finite claims

* `C1 : stmt_C1`, `C1' : stmt_C1'`: equation (1) of the note fails at `k = 6` and at `k = 10`;
* `C2 : stmt_C2`, `C2' : stmt_C2'`: equation (2) of the note is false; the first two examples of Corollary 5.1;
* `r3 : stmt_r3`: the first values in Table 1 of the note for `r = 3`;
* `small : stmt_small`: Theorem 1.1 of the note for `1 ≤ k ≤ 12`.
-/

namespace SGDiam

open SGCrit

/-- (C1) Equation (1) fails at `k = 6`: the pair of `SG(14,6)` named in the note is at distance `5`, and
`D(SG(14,6)) = 5 ≠ 4`. -/
theorem C1 : stmt_C1 := by
  refine ⟨dist_u14_w14, diam_14_6, by decide, fun h => ?_⟩
  have h6 := h 6 (by decide)
  rw [show 2 * 6 + 2 = 14 from rfl, diam_14_6] at h6
  exact absurd h6 (by decide)

/-- (C1') Equation (1) fails at `k = 10`: `D(SG(22,10)) = 8 ≠ 7`, with a pair at distance `8`. -/
theorem C1' : stmt_C1' := ⟨dist_u22_w22, diam_22_10, by decide⟩

/-- (C2) Equation (2) is false, by its instance `k = 10`, `r = 2` (Corollary 5.1, first example). -/
theorem C2 : stmt_C2 := by
  refine ⟨diam_22_10, diam_23_10, fun h => ?_⟩
  have h10 := (h 10 2 le_rfl (by decide)).2
  rw [show 2 * 10 + 2 = 22 from rfl, show 22 + 1 = 23 from rfl, diam_22_10, diam_23_10] at h10
  exact absurd h10 (by decide)

/-- (C2') Corollary 5.1, second example: `D(SG(24,11)) = 9` and `D(SG(25,11)) = 7`. -/
theorem C2' : stmt_C2' := ⟨diam_24_11, by decide, diam_25_11⟩

/-- The first values in Table 1 for `r = 3`. -/
theorem r3 : stmt_r3 := ⟨diam_17_7, diam_19_8, diam_21_9, diam_23_10, diam_25_11⟩

/-- Theorem 1.1 of the note for `1 ≤ k ≤ 12`. -/
theorem small : stmt_small := by
  intro k hk1 hk2
  interval_cases k
  · exact diam_4_1
  · exact diam_6_2
  · exact diam_8_3
  · exact diam_10_4
  · exact diam_12_5
  · exact diam_14_6
  · exact diam_16_7
  · exact diam_18_8
  · exact diam_20_9
  · exact diam_22_10
  · exact diam_24_11
  · exact diam_26_12

end SGDiam
