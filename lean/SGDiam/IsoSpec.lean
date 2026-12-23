import SGDiam.DrumSpec

/-!
# Theorem 2.1 of the note and Theorem 1.1 for every `k ≥ 1` with no named input (statements)

`stmt_st`: Theorem 2.1 of the note (Simonyi and Tardos, Theorem 4 in the numbering of arXiv:1912.03724v1), that is,
`STDrumIso k` of `SGDiam.DrumSpec` for every `k ≥ 1`. `stmt_thm11_all`: Theorem 1.1 of the note for every `k ≥ 1`,
with no named input. Both are proved in `SGDiam.DrumIso`. As in `SGDiam.Spec`, the diameter is Mathlib's
`SimpleGraph.diam`; the value asserted in `stmt_thm11_all` is positive (`noteFormula k ≥ 1` for `k ≥ 1`), which
implies connectivity, so it is the usual diameter.
-/

namespace SGDiam

open SGCrit

/-- **Theorem 2.1 of the note** for every `k ≥ 1`: `SG(2k+2,k)` is isomorphic to the reduced drum `D'_{k+1}`. -/
def stmt_st : Prop :=
  ∀ k : ℕ, 1 ≤ k → STDrumIso k

/-- **Theorem 1.1 of the note for every `k ≥ 1`**: `D(SG(2k+2,k)) = ⌈3k/4⌉`. -/
def stmt_thm11_all : Prop :=
  ∀ k : ℕ, 1 ≤ k → (SG (2 * k + 2) k).diam = noteFormula k

end SGDiam
