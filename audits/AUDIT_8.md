# Closing check: Corollary 4.4, the corrected headers and documentation strings, and the README

Read-only review, 2026-12-24; nothing was built or run. "README" is the README of this package (state of 10:15:20), "note" is a later text of version 2 of the note
(10:11:17); the changed Lean files are those of 10:14:36.

## Verdict

**SOUND.** Findings: 0 blocking, 0 should-fix, 3 nits. One item stays open until the clean build has finished (S4 below).

- `stmt_cor44` is Corollary 4.4 of the note: ⌈k/3⌉ is `(k + 2) / 3`, `r + 3 ≤ k` is r ≤ k - 3, and k ≥ 1, r ≥ 2 follow. It is not vacuous (k = 9,
  r = 6), and as the value is 4, `diam` is the usual diameter. The note's proof is correct.
- The header of `Four.lean` describes the proof correctly. `Tight` says that every gap has at most two elements. `succ_mem_of_tight` is the count
  "one element in each gap", done by sending each element of the neighbour to the element of `u` before it. `exists_tight1` and `exists_tight2`
  have the stated gaps, and `four_le_ediam_of_le` excludes walks of length 1, 2 and 3 as described (and u = v). This argument comes from my
  second report, so its correctness rests on the Lean check, not on this review.
- The headers of `Spec.lean`, `SpecUpper.lean` and `SGDiam.lean` and the documentation strings of `steps` and `edist_le_of_class` are correct.
- README: the five sections named in the request are accurate, except for N1 and N2.

## Findings

**N1.** README l. 235 lists "the bounds for `3 ≤ r ≤ k − 4`" as not formalized. The lower bound 4 is now proved (`four_le_ediam_of_le`, l. 95-97).
Write "the upper bound `k − r + 1` for `3 ≤ r ≤ k − 4`".

**N2.** README l. 292-293: Lemma 4.6 and Proposition 4.7 of the earlier text were dropped too; `AUDIT_4` cites the first and `AUDIT_6` both. Write
"Lemmas 4.3 and 4.6, Proposition 4.7 and Theorem 4.8 there were dropped".

**N3.** Four.lean l. 73 (`exists_of_seq`): the documentation string names a set but not the claim. Write "If `f` increases by at least `2` in every step
and `f j + 2 ≤ N` for `j < k`, then `f 0, …, f (k-1)` are the elements of a vertex of `SG(N,k)`."

## Findings of the second report

- **S1** ("Not formalized" incomplete): resolved in the README and in `Spec.lean`. The triples (a,t,Δ) of Section 3 are still mentioned only on
  README l. 137-138, which is enough.
- **S2** ("gaps" undefined in the proof of Lemma 5.2): resolved, note l. 235.
- **S3** (meaning of `diam`): resolved, README l. 35-38 and SpecUpper.lean l. 16-17.
- **S4** (axiom report): the text is resolved; README and `SGDiamAxioms.lean` both have 40 lines. The report itself is **open until the clean build has
  finished**: at 10:17 UTC I found no record of it. It must also cover the present `Four.lean`, `Upper.lean` and `SpecUpper.lean`, which were written
  (10:14:36) after development build 7 had ended (10:14:25).
- **N1** (old numbers): resolved except for N2 above.
- **N2** ("free edge" undefined): resolved, README l. 162-163.
- **N3** (`steps`, `edist_le_of_class`, `cnt_nb_add`): resolved.
- **N4** (range of Θ(k/r) in the abstract): resolved.
- **N5** (bound also attained for r = 6 and 7): not adopted; it was optional.
- **Section E** (D = 4 for 2⌈k/3⌉ ≤ r ≤ k-3): adopted as Corollary 4.4 and proved in Lean.
