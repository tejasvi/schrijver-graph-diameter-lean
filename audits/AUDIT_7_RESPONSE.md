# Response to AUDIT_7 (final form of Theorem 4.3, consequences, numbering, README)

2026-12-24, 10:2xZ. Verdict: SOUND WITH FIXES; 0 blocking, 4 should-fix, 5 nits. All fixes are in text; no proof, statement or definition had
to change.

- **S1** (list "Not formalized" incomplete): the README now also lists that `SG(n,k)` is vertex-critical (Section 1), the results on Kneser graphs
  quoted in the proof of Proposition 4.1 (Section 4, not needed here), that Lemma 5.1 is stated for the last position of the cycle only, the
  description of vertices by the sets `Π_q ∖ {c}` in Lemma 6.2 (2), the vertices between the ends of the walk in Lemma 6.4, and the comparisons of
  the values for `r ≤ 4` with `3k/(r+2)` and of those for `r = 4` with `⌈k/2⌉` and with the bound of Theorem 4.3. `Spec.lean` has a shorter form
  of the same list.
- **S2** (the word "gaps" in the proof of Lemma 5.2 of the note): sent to the author; corrected in the next draft of the note.
- **S3** (`diam` of a disconnected graph): the README says "the inequalities for diameters"; the explanation is now in the header of `SpecUpper`
  and covers all its statements.
- **S4** (axiom report with 38 lines not on record): the final clean build contains all files, including the root module and the axiom check. With
  Corollary 4.4 the check has 40 lines.
- **N1** the table of old numbers in the README is completed and covers this report's predecessor as well. **N2** "free edge" is defined at its
  first use. **N3** `steps`: "by at least `s⌊r/2⌋`"; `edist_le_of_class`: the bound `d(u,v) ≤ T + 2` is named; the README states `cnt_nb_add` for
  the elements of a vertex in one class. **N4**, **N5** concern the note: N4 is corrected there; N5 (further cases in which the bound is attained)
  was sent to the author, whose sentence speaks only of `r = 4` and is correct as it stands.

**Section E, new exact value `D(SG(2k+r,k)) = 4` for `2⌈k/3⌉ ≤ r ≤ k-3`:** the note now has it as Corollary 4.4, with the lower bound cited from
Ledezma et al. In Lean it is `cor44` (`SGDiam/Mono/Four.lean`), and the lower bound `D ≥ 4` for `1 ≤ r ≤ k-3` is proved directly with the two
vertices proposed in the report (`four_le_ediam_of_le`), so there is no named input.
