# Follow-up audit: D(SG(2k+r,k)) <= ceil(k/m) + 1 with m = floor(r/2), its consequences, the numbering and the README

Read-only review, 2026-12-24. Nothing was built or run; all calculations are by hand.

"Note" is a later text of version 2 of the note, "README" is the README of this package; Lean files are in `lean/`. State reviewed, by
modification time (I computed no hashes): note 09:52:28, README 09:55:46, changed Lean files 09:54:29 to 09:54:47.

## Verdict

**SOUND WITH FIXES.** All fixes are in text; no proof, statement or definition has to change.

- **Theorem 4.3, in the note and in Lean: SOUND.** The consequences (`stmt_upper_cor`, `stmt_order`, `stmt_not_three`) are fair and correctly proved.
- **Numbering: correct everywhere.**
- **README:** "Not formalized" is not complete for this draft (S1), and two other passages need a correction (S3, S4).
- **Note:** one term has lost its definition (S2).

Findings: 0 blocking (B), 4 should-fix (S), 5 nits (N).

## Findings

**S1. README l. 221-237 and `SGDiam/Spec.lean` l. 29-33: the list "Not formalized" is not complete.** Missing:

- Section 7, new: the sentence that the row r = 4 equals ⌈k/2⌉ except for k = 8, 10, 16, *where the bound of Theorem 4.3 is attained*, and the
  sentence that the values for r <= 4 are close to 3k/(r+2). As Theorem 4.3 is formalized, a reader may take its sharpness as checked too.
- Section 6: the first sentence of Lemma 6.2 (2), that Π_q \ {c} is a vertex with particles q, c-1, c. The sets Π_q do not occur in Lean; such a
  vertex is given only by its particles. In Lemma 6.4, `merge` states the length and the last vertex of the walk, not the vertices in between.
- Section 4: the distances and the diameter of Kneser graphs that the proof of Proposition 4.1 quotes from Valencia-Pabon and Vera.
- Section 1: that SG(n,k) is vertex-critical. Only the chromatic number is listed.
- Said elsewhere in the README, but not in the list: Lemma 5.1 is proved only for the last position of the cycle (l. 169-170), and the
  description of the triples (a,t,Δ) that occur in Section 3 is not used (l. 133-134) and not proved.

*Fix:* add to the README: "In Section 4: the results on Kneser graphs quoted in the proof of Proposition 4.1 (not needed here)"; "In Section 6: the
description of the vertices of Lemma 6.2 (2) as sets Π_q ∖ {c} (here they are given by their particles) and, in Lemma 6.4, the vertices between
the two ends of the walk"; in the item on Section 7, "the comparison of the values for r ≤ 4 with 3k/(r+2), and of those for r = 4 with ⌈k/2⌉
and with the bound of Theorem 4.3"; in the item on Section 1, "vertex-critical". Shorten accordingly for `Spec.lean`.

**S2. Note l. 227 (proof of Lemma 5.2): "each of the k gaps of A in C^(z)" is now undefined.** "Gap" was defined in the part of Section 4 that was
removed; the "opposite gap" of Section 6 is something else.
*Fix:* "one element from each of the k maximal sets of consecutive elements of C^(z) outside A".

**S3. README l. 34-37 and SpecUpper.lean l. 44-47: the explanation of `diam` does not cover all new statements.** The README treats "the
inequalities between diameters" and positive values. The upper bounds in `upper_cor` and `not_three` are neither, and both would hold trivially
if `diam` were the value 0 of a disconnected graph. In `SpecUpper` the explanation stands only at `stmt_upper_cor`, not at `stmt_not_three`.
*Fix:* in the README, "the inequalities for diameters below"; in `SpecUpper`, move the sentence to the header.

**S4. README l. 112-113 ("38 lines" of `#print axioms`): not yet on record.** The report in development build 5 has 36 lines; `order` and `not_three` are
missing. It is also older than the present `Upper.lean` and `SpecUpper.lean` (the recorded hashes differ between the development builds 5 and 6). The
present `SGDiam.lean` and `AxiomsCheck/SGDiamAxioms.lean` (both changed at 09:54:29) are in none of the development builds 1 to 6, so not
all files have been compiled in their final form. `Order.lean` itself compiled in development build 6, without messages.
*Fix:* include both files in the final build and check that it prints 38 lines with at most the three axioms.

**N1.** README l. 273-275: the translation of old numbers is incomplete. The paragraph after Lemma 4.4, cited in `AUDIT_4`, is now Lemma 6.2 (1).
`AUDIT_6` uses the same old numbers: its Lemma 4.3 is not Theorem 4.3, and its Theorem 4.8 is the old upper bound. Say so.

**N2.** README l. 158, 161, 185: "free edge" is no longer a term of the note. Define it at the first use: an edge {a, a+1} of the cycle that the
vertex does not meet.

**N3.** Upper.lean l. 537-538 (`steps`): write "by at least `s⌊r/2⌋`". L. 584-585 (`edist_le_of_class`): name the bound, `d(u,v) ≤ T + 2`. README
l. 201-202: `cnt_nb_add` is stated for the elements of `u` in one class, not for "a set B".

**N4.** Note l. 32 (abstract): "D(SG(2k+r,k)) = Θ(k/r)" needs the range 2 <= r <= k, as in Section 4. For r much larger than k it is false (D = 2).

**N5.** Note l. 421 names only r = 4 for the sharpness of Theorem 4.3. By Table 1 the bound is also attained for r = 6 at k = 11, 12, 14, 15, 17 and
for r = 7 at k = 12.

## A. Theorem 4.3

The proof is correct and complete, including Lemma 4.2.

- *Classes.* Each of the two pairs of sums adds up to 2k, so one sum in each pair is at most k. After s and t steps with s + t = T, both walks are
  at the same class exactly because P_u = P_v for even T and P_u ≠ P_v for odd T.
- *Numbers of steps.* s = min{T, ⌊x/m⌋} gives 0 <= x-sm <= m, in the case s = T because x <= k <= (T+1)m. With (x-sm) + (y-tm) <= k-Tm <= m the total
  is at most m, also when y < tm.
- *Common neighbour.* P, without n-1 if n is odd and P = 𝓔, is independent with k+m elements, so k of them lie outside u' ∪ v'.
- *Checks.* For (k,r) = (1,2), (2,2), (1,3), (2,3), (3,2) the bound is 2, 3, 2, 3, 4 and D is 1, 2, 1, 2, 3. All entries of Table 1 respect it.

`stmt_upper` is Theorem 4.3: (k+m-1)/m is ⌈k/m⌉ since m >= 1, and `ediam` includes connectedness. `stmt_upper_cor` is the sentence after it.
`Upper.lean` follows the proof: `c` and `(c+T) % 2` are P_u and P_v, s is the same, `steps` iterates Lemma 4.2, and `edist_le_two_of_few` uses the
positions of the class below 2(k+m), which is P without n-1 where needed. The differences in `step` are those of my first report.

## B. Consequences

- `stmt_order` is a fair version of the Θ-statement: the constants 1 and 5 do not depend on k or r. The lower bound also forces D > 0. The proof is as
  documented: r(⌈(k-1)/r⌉ + 1) >= k, and 3k + 2r <= 5k for r <= k.
- `stmt_not_three` is fair: for every C some k has 3k/(r+2) - D > C, so the difference is unbounded, which refutes O(1). C may depend on r. The proof
  is as documented, with k = (r+2)r(C+2) and the bounds for even and odd r.

## C. Numbering

I compared every number in all files of `SGDiam`, not only the listed ones, and in the README with the draft: Theorems 1.1-1.3, 2.1, 4.3, Proposition 4.1,
Lemmas 2.2, 4.2, 5.1-5.4, 6.1-6.6, Remarks 3.1, 5.5, Corollary 7.1, Conjecture 7.2, Table 1, equations (1)-(3) and the sections. All agree.

The descriptions match too. Lemma 6.1 is `card_free`, `exists_tri`, `exists_isP`, `IsP.unique` and `IsP.free`. Lemma 6.2 (1) is `adj_step`; (2) is
`adj_lump1` (also for q-1, by symmetry), `adj_lump3` and `adj_lump3'`, apart from the sets Π_q (S1). Lemma 6.3 is `express`, 6.4 is `merge` (S1), 6.5 is
`walk3`, 6.6 is `exists_walk`.

## D. README

Accurate except for S1, S3, S4 and N1-N3.

- *Section 4* is covered as far as its numbered statements, the three consequences and the Θ-statement go. Not covered: the quoted results on
  Kneser graphs (S1), and three short comparisons (Proposition 4.1 exceeds 4 for k >= 3r+2; a factor of about 2 for even r; Theorem 1.3 is better for
  r = 3), which need no entry.
- *End of Section 7:* `not_three` is described correctly and D(SG(54,25)) = 12 is listed. The other two new sentences are missing (S1).
- Also checked: the numbers of version 1 (Theorem 4.8, Corollary 5.1, Conjecture 5.2) against its released README; the six `set_option` lines; the
  sizes of the Lean files of version 1, which differ only for `Spec.lean` and `SGDiam.lean` (contents and the axiom check not compared).

## E. Anything else

- The proofs of the new Lemmas 6.1 and 6.2 in the note are correct, and every `\ref` in the draft has a label.
- **A new exact value the note could state: D(SG(2k+r,k)) = 4 for 2⌈k/3⌉ <= r <= k-3.** The results of [LPTV] quoted in Section 1 give it only for
  r = k-3. (By hand; not checked by Lean or computer.) *Upper bound:* then k <= 3m, so Theorem 4.3 gives D <= 4. *Lower bound:* Corollary 4 of
  [LPTV], or directly, for 1 <= r <= k-3: let u and v contain 0, and let their gaps (maximal sets of consecutive positions outside the vertex)
  have, in this order from 0, the sizes 1, 1, 1, then r times 2, then k-r-3 times 1 for u, and 1, 2, then r-1 times 2, then k-r-1 times 1 for v.
  All k gaps have size at most 2, so a neighbour has exactly one element in each. Hence every neighbour of u contains 1 and 5, and every
  neighbour of v contains 1. As 0 lies in both u and v, they are not adjacent; as 5 lies in v, they have no common neighbour; and as two vertices
  that contain 1 are not adjacent, there is no walk of length 3.
