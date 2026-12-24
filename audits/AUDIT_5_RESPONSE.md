# Response to the follow-up audit (Proposition 4.1, the additions for Section 1, the README)

Verdict of the review: SOUND WITH FIXES (one blocking item, one should-fix, four nits). No statement or proof that was
reviewed has changed since. All findings are addressed as follows.

- **B1** (no successful compile of `Mono/Cases` on record): the final build compiles all 33 Lean files from an empty object
  directory, in the order of `lean/BUILD_ORDER.txt`. Every file returns 0, no library module prints anything, and the axiom
  check prints 33 lines without an error (`build_final/`, `VERIFICATION.md`). The README says that the axiom check reports
  at most `propext`, `Classical.choice` and `Quot.sound`.
- **S1** (the Review section): the README names both reports of version 2 and both responses, and says what each covers. It
  also says that the published copies of all reports were edited: internal paths, folder and machine names, and passages
  about local working conditions were replaced by neutral descriptions or shortened; findings and verdicts were not
  changed. This was checked for the three reports of version 1 against the list of replacements used for them.
- **N1** ("the statements of Section 1" too broad): now "Section 1 on `SG(2k+1,k)` and on equation (1)" in `Spec`,
  `Mono/Cases`, the root module and the README. The results that Section 1 quotes from the literature are listed under "Not
  formalized", in `Spec` and in the README.
- **N2** (the list in `Spec` shorter than the README's): the computation at the end of Section 6 and the cases of
  Conjecture 1 decided by computed values are added to `Spec`.
- **N3** (more of Lemma 4.2 is proved than stated): `Spec` and the README now mention, for every `r ≥ 1`, `card_free` and
  `eq_of_dbl`.
- **N4** (small points): the documentation strings of `walk_counts`, of `R1` and of the root module, and the README
  sentence on the changed documentation strings of version 1, are corrected as suggested.
