import SGCrit.Spec
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Algebra.Ring.Parity

/-!
# An upper bound for `D(SG(2k+r,k))` for all `r ≥ 2`: statements (Theorem 4.3 of the note)

* `stmt_upper`: Theorem 4.3, `D(SG(2k+r,k)) ≤ ⌈k/⌊r/2⌋⌉ + 1` for `k ≥ 1` and `r ≥ 2`, that is, `⌈2k/r⌉ + 1` for even `r`
  and `⌈2k/(r-1)⌉ + 1` for odd `r`.
* `stmt_upper_cor`: the consequences stated after Theorem 4.3: `D < 2k/r + 2` for even `r`, `D < 2k/(r-1) + 2` for odd
  `r`, and `D < 3k/r + 2` for every `r ≥ 2`.
* `stmt_cor44`: Corollary 4.4, `D(SG(2k+r,k)) = 4` for `2⌈k/3⌉ ≤ r ≤ k - 3`.
* `stmt_order`: with Proposition 4.1, `k/r ≤ D < 5k/r` for `2 ≤ r ≤ k`, so `D` has order `k/r` uniformly in this range.
* `stmt_not_three`: the remark at the end of Section 7 that `D` is not `3k/(r+2) + O(1)` for `r = 6` and for `r ≥ 8`.

Mathlib's `diam` is `0` for a disconnected graph. By `stmt_upper` the graph `SG(2k+r,k)` is connected for `k ≥ 1` and
`r ≥ 2`, so `D` is the usual diameter in all these statements.

They are proved in `SGDiam.Mono.Upper` (`upper`, `upper_cor`), `SGDiam.Mono.Four` (`cor44`) and `SGDiam.Mono.Order`
(`order`, `not_three`), with no named input.
-/

namespace SGDiam

open SGCrit

/-- **Theorem 4.3 of the note**: `D(SG(2k+r,k)) ≤ ⌈k/m⌉ + 1` with `m = ⌊r/2⌋`, for `k ≥ 1` and `r ≥ 2`. The bound is
stated for Mathlib's extended diameter, which is infinite for a disconnected graph. Here `⌈k/m⌉` is written as the
integer quotient `(k + m - 1) / m`. -/
def stmt_upper : Prop :=
  ∀ k r : ℕ, 1 ≤ k → 2 ≤ r → (SG (2 * k + r) k).ediam ≤ (((k + r / 2 - 1) / (r / 2) + 1 : ℕ) : ℕ∞)

/-- The consequences stated after Theorem 4.3, for `k ≥ 1` and `r ≥ 2`: `D < 2k/r + 2` if `r` is even,
`D < 2k/(r-1) + 2` if `r` is odd, and `D < 3k/r + 2` in all cases, where `D = D(SG(2k+r,k))` (written without
fractions). -/
def stmt_upper_cor : Prop :=
  ∀ k r : ℕ, 1 ≤ k → 2 ≤ r →
    (Even r → r * (SG (2 * k + r) k).diam < 2 * k + 2 * r) ∧
      (Odd r → (r - 1) * (SG (2 * k + r) k).diam < 2 * k + 2 * (r - 1)) ∧
      r * (SG (2 * k + r) k).diam < 3 * k + 2 * r

/-- **Corollary 4.4 of the note**: `D(SG(2k+r,k)) = 4` for `2⌈k/3⌉ ≤ r ≤ k - 3`. Here `⌈k/3⌉` is written as the integer
quotient `(k + 2) / 3`. -/
def stmt_cor44 : Prop :=
  ∀ k r : ℕ, 2 * ((k + 2) / 3) ≤ r → r + 3 ≤ k → (SG (2 * k + r) k).diam = 4

/-- `k/r ≤ D(SG(2k+r,k)) < 5k/r` for `2 ≤ r ≤ k`: the diameter has order `k/r`, uniformly in `2 ≤ r ≤ k`. -/
def stmt_order : Prop :=
  ∀ k r : ℕ, 2 ≤ r → r ≤ k →
    k ≤ r * (SG (2 * k + r) k).diam ∧ r * (SG (2 * k + r) k).diam < 5 * k

/-- For `r = 6` and for every `r ≥ 8`, `D(SG(2k+r,k))` is not `3k/(r+2) + O(1)`: for every constant `C` there is a
`k ≥ 1` with `D(SG(2k+r,k)) + C < 3k/(r+2)`. -/
def stmt_not_three : Prop :=
  ∀ r : ℕ, r = 6 ∨ 8 ≤ r → ∀ C : ℕ, ∃ k : ℕ, 1 ≤ k ∧ (r + 2) * ((SG (2 * k + r) k).diam + C) < 3 * k

end SGDiam
