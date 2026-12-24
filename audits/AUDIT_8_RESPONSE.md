# Response to AUDIT_8 (closing check: Corollary 4.4, headers, README)

2026-12-24, 10:2xZ. Verdict: SOUND; 0 blocking, 0 should-fix, 3 nits. All three are done.

- **N1** the README now lists only the upper bound `k − r + 1` for `3 ≤ r ≤ k − 4` as not formalized; the lower bound `4` is `four_le_ediam_of_le`.
- **N2** the README names all statements of the earlier text that were dropped: Lemmas 4.3 and 4.6, Proposition 4.7 and Theorem 4.8.
- **N3** the documentation string of `exists_of_seq` states the claim.
- **S4 of the second report** (axiom report): the final clean build contains the present version of every file. Its output is in `build_final/`: 37
  modules with exit code 0, and 40 axiom lines with at most `propext`, `Classical.choice` and `Quot.sound`.
