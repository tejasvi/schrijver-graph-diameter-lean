# Response to the audit of the modules `DrumSpec`, `DrumDist`, `Thm11` and the README

The audit found the Lean statements faithful and the proofs sound (verdict SOUND WITH FIXES, no MUST findings). Every
SHOULD finding and every NOTE that asks for a change has been applied as below. The README line numbers in the audit
refer to the draft it read; the released README is the corrected text. After the docstring changes, all modules were
compiled again from an empty olean directory; that build is the one recorded in `build_final/`, and the axiom check
was run again in it.

## SHOULD

- **S1** (connectivity and Mathlib's values 0): fixed with the suggested text. The README now says that Lemma 2.2 and
  equation (3) include the statement that the graph is connected, and that every other distance or diameter asserted
  is positive.
- **S2** (description of the upper bound of Section 3): fixed with the suggested text. The README now says that
  `Thm11.lean` proves `4R ≤ 3h` from `R ≤ X₁, …, R ≤ X₄` and the definition of `β` by one call of `omega`, in place of
  the note's summation, its case analysis on `k mod 4` and the remark on `X₂ = X₃`, and that the conditions on the
  triples `(a, t, Δ)` are not needed.
- **S3** ("Not formalized" list): fixed with the suggested list. It now also names the properties of `γ` stated in
  Section 2 other than `γ ∘ γ = id`, the identity `D(SG(2k+1,k)) − D(SG(2k+2,k)) = ⌊k/4⌋`, Remark 3.1, and the
  computations of Section 5 other than those formalized (the check of the formula of Conjecture 5.2 for
  `31 ≤ k ≤ 45`, `D(SG(54,25)) = 12`, and the consistency of Table 1 with Conjecture 1 of Ledezma et al.).
- **S4** (title): the title is now "SGDiam — Lean 4 check of "Diameters of Schrijver graphs" (Theorem 1.1 from one
  named input; finite claims with no named input)", and `CITATION.cff` uses the same wording.

## NOTE

- **N1–N6** (README wording): applied as suggested. `SG(n,k)` is now attributed to `lean/SGCrit/Spec.lean`; the
  named input is described as the only one used by the theorems of this package; the heading says `k ≥ 1`; both terms
  of Lemma 2.2 that change with the layer numbering are translated; the potential on `D'_h` is described with
  `drumDist`; the reproduced definitions of `SGCrit/Spec.lean` are described as not used here.
- **N7** (placeholders): filled when the release is assembled, from the recorded build. The note's version is
  identified by the sha256 of its `main.tex`. The kernel time quoted is the sum of the wall-clock times of `Small` and
  `Big`, the two modules that evaluate the checks of the finite claims, and the peak memory is the larger of their
  two peaks.
- **N8** (`DrumSpec.lean` docstring), **N9** (`Thm11.lean` module docstring), **N10** (`SGDiam.lean` docstring),
  **N11** (`SGDiam/Spec.lean`, the "Not formalized" sentence): applied as suggested. These are changes to docstrings
  only; no statement or proof changed.
- **N12** (build evidence): the recorded build is the clean build made after these changes, and the hashes in
  `VERIFICATION.md` are those of the files it compiled.
- **N13** (release rules): no change needed.
- **N14** (Theorem 2.1): no change. The isomorphism remains the named input `STDrumIso k`; the README says so in the
  first paragraph, in the results and in "Not formalized".
