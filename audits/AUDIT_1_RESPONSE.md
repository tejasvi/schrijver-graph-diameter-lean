# Response to Audit 1 (Lean check of the finite claims of "Diameters of Schrijver graphs")

The audit found SOUND WITH FIXES: one MUST finding (compiler warnings), two SHOULD findings (documentation) and nine
NOTEs. All are addressed below. No statement checked by the audit changed. One statement, `stmt_r3`, was added after
the audit (see the last section).

The fixed tree was rebuilt from scratch in dependency order: 12 files, all with exit code 0, no errors and no
warnings. The six `#print axioms` lines all report `[propext, Classical.choice, Quot.sound]` (`build_final/`).

## MUST finding

**1. Warnings at `SGDiam/Gen.lean:125`.** Fixed: the proof is now `by simp at hi hi1`. The compiler output of every
library module of the final build is empty.

## SHOULD findings

**1. Citation of Theorem 6.** Fixed. The header of `SGDiam/Spec.lean` cites Theorem 6 and Conjecture 2 of
arXiv:2112.01884v2 and the journal version (Discrete Applied Mathematics 350 (2024) 15–30, where Theorem 6 is
numbered Theorem 5), and says that the names `PublishedTheorem6` and `PublishedConjecture2` follow the arXiv
numbering. The docstrings of `publishedFormula`, `PublishedTheorem6` and `PublishedConjecture2` say the same. The
spelling "Valencia-Pabon" follows the note.

**2. The vendored `SGCrit` files.** The vendored bytes are unchanged. The header of `SGDiam/Spec.lean` and the README
now say that `SGCrit/Spec.lean` and `SGCrit/Basic.lean` are verbatim copies from the Lean formalization of the note
"Edges at regular vertices of Schrijver graphs are critical", that this package uses only `SG`, `SGVert`, `CycIndep`,
`cycSucc`, the rotations `rot`, `rotSet` and lemmas about them, and that the other declarations of `SGCrit.Spec` are
statements proved only in that formalization, whose module `SGCrit.Main` is not part of this package.
`VERIFICATION.md` records that the two files are byte-identical to that record.

## NOTE findings

**1. Mathlib's `dist` and `diam`.** The suggested sentence was added to the header of `SGDiam/Spec.lean` and to the
README.

**2. The pair `u22`, `w22`.** The docstrings of `u22`, `w22` and `stmt_C1'`, and the README, now say that the pair was
found by computer search and is not listed in the note.

**3. `stmt_C2'`.** Its docstring now says that the values show that (2) fails at `(k, r) = (11, 2)`, since
`9 > 7 + 1`. The statement itself is unchanged.

**4. The build bypasses the lakefile.** The README says that the recorded build compiled each file with `lean` in the
order of `lean/BUILD_ORDER.txt`, against a prebuilt Mathlib at the pinned commit, and that `lean/lakefile.toml` is
provided for convenience. No `lake` build was run for this record, and none is claimed.

**5. Docstrings in `SGDiam/Main.lean`.** Each theorem docstring now states its claim and its place in the note
(equations (1) and (2), Corollary 5.1, Table 1, Theorem 1.1). The labels `C1`, `C1'`, `C2`, `C2'` are kept; the README
lists each theorem with its statement.

**6. Code nits.** `SGDiam/Rot.lean` now uses `SGCrit.rot`, `SGCrit.rotSet` and their lemmas from the vendored
`SGCrit/Basic.lean` (`card_rotSet`, `CycIndep.rotSet`, `rotSet_injective`, `disjoint_rotSet`, `mem_rotSet`,
`rot_mem_rotSet`) instead of its own copies; only `rot_val` and
`rot_rot_of_add` remain local. `LinIndep` is renamed `NoTwoConsec`. The module docstrings of `SGDiam/Small.lean` and
`SGDiam/Big.lean` say that the certificates (orbit representatives, pairs and indices) were found by a separate
script, are not trusted, and are checked by the kernel.

**7. Release files.** The release folder has a README (with the scope and a "Not formalized" section), `LICENSE`,
`CITATION.cff`, `VERIFICATION.md` and `SHA256SUMS`.

**8. `set_option maxHeartbeats`.** No change needed. The option, scoped to one theorem each, is now on the five
theorems of `SGDiam/Big.lean`.

**9. Fidelity against the note's account of the published paper.** No change needed.

## Independent recomputation

The auditor could not run its own recomputation. The values were also computed by the two programs described in
Section 5 of the note and by the separate script that produced the certificates. The formal guarantee is the kernel
check, which does not depend on any of these programs.

## Added after the audit

- `stmt_r3` (`SGDiam.r3`): the first values in Table 1 of the note for `r = 3`, `D(SG(2k+3,k)) = 5, 6, 6, 6, 7` for
  `k = 7, …, 11`, described as consistent with Conjecture 5.2. The new cases `SG(17,7)`, `SG(19,8)` and `SG(21,9)`
  use the same check as the audited cases (`diam_eq_of_check` in `SGDiam/Check.lean`), with their own certificates.
  This statement was not covered by the audit.
- The docstrings cite the numbering of the note: Theorem 1.1, equations (1) and (2), Section 4, Corollary 5.1,
  Conjecture 5.2 and Table 1.
- The final version of the note is titled "Diameters of Schrijver graphs", and its Section 4 was rewritten. The
  statements checked here (Theorem 1.1, equations (1) and (2), Table 1, Corollary 5.1 and Conjecture 5.2) are unchanged;
  the docstrings and the README use the final title and numbering.
