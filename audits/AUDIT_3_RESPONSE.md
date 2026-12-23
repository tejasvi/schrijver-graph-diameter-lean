# Response to the audit of the modules `IsoSpec`, `DrumIso` and the README

The audit found the statements faithful, the isomorphism genuine and the proofs sound (verdict SOUND WITH FIXES, no
MUST findings). Every SHOULD finding and the NOTEs that ask for a change have been applied as below; the README line
numbers in the audit refer to the draft it read. After the docstring changes, all 17 modules were compiled again from
an empty olean directory, and the axiom check was run again in that build, which is the one recorded in `build_final/`.

## SHOULD

- **S1** (description of `nbr_class`): fixed with the suggested text. The README now says that a disjoint independent
  `k`-set contains at most one point of each pair of consecutive points of the complement, that `nbr_class` assumes
  the layer of `u` to be less than `k`, and that `Phi_adj` handles layer `k` through `γ(u)`.
- **S2** (row `r = 2` of Table 1): fixed with the suggested text. "Not formalized" now names the values of Table 1 for
  `r ≥ 3` only and notes that the row `r = 2` (`⌈3k/4⌉` for `6 ≤ k ≤ 22`) is covered by `thm11_all`.
- **S3** (`cycPred`): fixed in the README, and in `SGDiam/Spec.lean` (N2).

## NOTE

- **N1** (`IsoSpec` docstring): applied; `STDrumIso k` is no longer called a named input there.
- **N2, N3** (`Spec.lean`): applied, including the reference to the row `r = 2` of Table 1; the long line is reflowed
  and no line of the Lean sources exceeds 120 characters.
- **N4** (comparison of (1) with Theorem 1.1 for general `k`): added to "Not formalized", together with the remark
  that, with `thm11_all`, the missing ingredient for the identity of Section 1 is `D(SG(2k+1,k)) = k`; the comparison
  is also named in the closing paragraph of `Spec.lean`.
- **N5** (title): the title is now "SGDiam — Lean 4 check of "Diameters of Schrijver graphs" (Theorems 1.1 and 2.1
  for every k ≥ 1 and the finite claims, with no named input)", and `CITATION.cff` uses the same wording.
- **N6** (Building and release files): the README now names the five graphs `SG(2k+3,k)`, `7 ≤ k ≤ 11`, for most of
  the kernel time and gives the elaboration times of `DrumIso` and `DrumDist`. `BUILD_ORDER.txt`, `VERIFICATION.md`
  and `build_final/` are generated from the recorded build (17 files, 16 library modules, 12 axiom lines).
- **N7** (redundant hypotheses, `eq_of_dbl` docstring): the `eq_of_dbl` docstring now states the hypothesis that a
  double point exists. The redundant hypotheses `hk` and `hn2` are left in place; as the audit notes, every use
  supplies them and none is trivializing.
- **N8** (headers and wording): applied. The headers of `DrumSpec`, `Thm11`, `IsoSpec` and `SGDiam.lean` say
  `k ≥ 1`; the list in `SGDiam.lean` is reworded; `IsoSpec` now notes that the value asserted in `stmt_thm11_all` is
  positive, so Mathlib's diameter is the usual one; the `DrumIso` module docstring mentions how `Phi_adj` handles
  layer `k`.
- **N9** (Review): applied.
- **N10–N13**: no change needed.
