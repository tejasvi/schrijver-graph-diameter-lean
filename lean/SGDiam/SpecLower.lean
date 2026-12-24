import SGCrit.Spec
import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# A lower bound for `D(SG(2k+r,k))`: statement (Proposition 4.1 of the note)

`stmt_prop41`: `D(SG(2k+r,k)) ≥ ⌈(k-1)/r⌉ + 1` for `k ≥ 2` and `r ≥ 1`. The note derives it from the diameter of the
Kneser graph (Valencia-Pabon and Vera). It is proved in `SGDiam.Mono.Prop41` (`prop41`), with no named input.
-/

namespace SGDiam

open SGCrit

/-- **Proposition 4.1 of the note**: `D(SG(2k+r,k)) ≥ ⌈(k-1)/r⌉ + 1` for `k ≥ 2` and `r ≥ 1`. Here `⌈(k-1)/r⌉` is
written as the integer quotient `(k + r - 2) / r`. -/
def stmt_prop41 : Prop :=
  ∀ k r : ℕ, 2 ≤ k → 1 ≤ r → (k + r - 2) / r + 1 ≤ (SG (2 * k + r) k).diam

end SGDiam
