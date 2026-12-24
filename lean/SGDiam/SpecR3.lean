import SGCrit.Spec
import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# The diameter of `SG(2k+3,k)`: statements (Theorem 1.3 of the note)

* `stmt_r3_bound`, the first part: the distance of any two vertices of `SG(2k+3,k)` is at most `⌊2k/3⌋ + 1`, for every
  `k ≥ 1`. It is stated with Mathlib's extended diameter `SimpleGraph.ediam`, which is `⊤` for a disconnected graph
  (the vertex set is nonempty here), so it includes that the graph is connected.
* `stmt_conj1_r2`, the second part: `D(SG(2k+3,k)) ≤ D(SG(2k+2,k))` for every `k ≥ 1`. This is the case `r = 2` of
  Conjecture 1 of Ledezma, Pastine, Torres and Valencia-Pabon (`D(SG(2k+r,k))` is non-increasing in `r` for
  `r ≥ 1`).

Proofs: `SGDiam.R3.Bound` (`r3_bound`) and `SGDiam.R3.Conj` (`conj1_r2`), with no named input.
-/

namespace SGDiam

open SGCrit

/-- **Theorem 1.3 of the note, first part**: any two vertices of `SG(2k+3,k)` are at distance at most `⌊2k/3⌋ + 1`
(`k ≥ 1`). -/
def stmt_r3_bound : Prop :=
  ∀ k : ℕ, 1 ≤ k → (SG (2 * k + 3) k).ediam ≤ ((2 * k / 3 + 1 : ℕ) : ℕ∞)

/-- **Theorem 1.3 of the note, second part**: the case `r = 2` of Conjecture 1 of Ledezma, Pastine, Torres and
Valencia-Pabon, for every `k ≥ 1`. -/
def stmt_conj1_r2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → (SG (2 * k + 3) k).diam ≤ (SG (2 * k + 2) k).diam

end SGDiam
