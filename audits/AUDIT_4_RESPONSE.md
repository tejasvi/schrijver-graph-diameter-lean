# Response to the audit of Theorems 1.2 and 1.3 (version 2 of the note)

Verdict of the review: SOUND WITH FIXES (no blocking finding, three should-fix, twelve nits). No statement that was
reviewed has changed. All findings are addressed as follows.

- **S1** (`r ≥ 1` missing in documentation strings and one README sentence): added in every place listed: `SpecMono`
  (header and `stmt_conj1_cases`), `SpecR3`, the root module, `Mono/Cases` (title and theorem), `Mono/Lower` (header), and
  the README.
- **S2** (Lemma 5.1 proved only in part): the missing part is now proved: `liftV_injective` (different vertices have
  different images, for any choices). `Lift.lean` and the README say that Lemma 5.1 is proved for the last position of the
  cycle and that the other positions are reduced to it by a rotation.
- **S3** (`SG(2k+1,k) = C_{2k+1}` not proved): now proved: `r1_cycle` (statement `stmt_r1_cycle`, theorem `cycle`): a
  bijection from the vertices of `SG(2k+1,k)` to the positions of the cycle under which adjacent vertices are exactly
  those at consecutive positions.
- **N1** (no theorem that the particles are the free edges): added `IsP.free` (from the general lemma `free_iff`, which
  `exists_isP` now uses).
- **N2** ("all cases proved in the note" too strong): now "the cases of Conjecture 1 that follow from Theorems 1.1, 1.2
  and 1.3", in `SpecMono` and the README; both say that the finitely many cases decided by computed values are not included.
- **N3** (Conjecture 1 not stated in the README): stated after equation (2). The bullet for `r = 1` is now "Section 1".
- **N4** (Lemmas 4.4 and 4.5 for `r = 3`): `Spec`, `Model` and the README now name the cases that are proved: the paragraph
  after Lemma 4.4, and Lemma 4.5 (2) for `d = 1` and `d = 3`.
- **N5** (descriptions in `Near`): the inner vertices of the walk of length 4 and the choice of `S` are described as they
  are; the documentation string of `cnt_deep` says "a lower bound for the number of deep letters".
- **N6** (`exists_short`): "with `m ≤ 3`" deleted.
- **N7** (outline of `Thm12`): the case `k = 1`, the use of `two_le_ediam` and the case of no common element are now
  mentioned; the README attributes the last one to the definition of adjacency.
- **N8** (connectivity in the README): `Conn.lean` is credited with the finiteness of the extended diameter and
  `Thm12.lean` with `connected`; the introductory remark now speaks of "the inequalities between diameters below".
- **N9** (`ediam` of the empty graph): "the vertex set is nonempty here" added in `SpecR3` and the README.
- **N10** (names): no change, as suggested.
- **N11** (release housekeeping): `lakefile.toml` has version 2.0.0. The release will record one full build of all files from
  an empty object directory; the Building and Review sections of the README are filled in from it.
- **N12** (files added during the review): `SpecLower` and `Mono/Prop41` (Proposition 4.1) are now imported by the root
  module and included in the axiom check, removed from the lists of what is not formalized, and described in the README.

Added at the same time: `stmt_compare` and `compare` (Section 1 of the note: the value in equation (1) is one less than
`⌈3k/4⌉` if `k ≡ 2 (mod 4)`, and equal to it otherwise). `SpecMono` now imports `SGDiam.Spec` for the two formulas. The
axiom check has 33 lines.
