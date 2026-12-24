# Audit: the upper bound D(SG(2k+r,k)) <= 2*ceil(floor(k/2)/floor(r/2)) + 2, paper proof and Lean

Read-only review, 2026-12-24. Nothing was built or run; all calculations are by hand.

Read: the written proof on which Section 4 of version 2 of the note is based ("the proof text"), `SGDiam/SpecUpper.lean`, `SGDiam/Mono/Upper.lean`, the definitions they
use (`SGCrit/Spec.lean`, `SGCrit/Basic.lean`, `Mono/Count.lean`, `Mono/Near.lean` l. 1-90, `Mono/Lower.lean`, `Mono/Conn.lean`), and, for the claims of the proof text about the note, an earlier text of version 2 ("the note").

Notation: n = 2k+r, m = floor(r/2), T = ceil(floor(k/2)/m), D = D(SG(2k+r,k)); Ev, Od = even, odd positions; between two sets, "n" means
intersection, as in the proof text.

## Verdicts

- **Paper proof: SOUND.** Every step holds, also for the smallest n.
- **Lean part: SOUND.** The two statements are the intended ones, and the proof follows the paper proof.

Findings: 0 blocking (B), 2 should-fix (S), 8 nits (N). S1 and S2 correct accompanying text; no proof step and no formal statement has to
change. Section E gives a stronger bound (one less for most k) that follows from the same lemma.

## Findings

**S1. Proof text l. 66-67 (Remark 2): Lemma 4.3 is still needed for Section 6.** Remark 2 lists only Lemmas 4.2, 4.4 and 4.5 as needed there. But
statement (W) of Section 6 (note l. 360) cites the paragraph after Lemma 4.4, and that paragraph begins "By Lemma 4.3" (note l. 200). If
Lemma 4.3 is deleted together with Lemma 4.6 and Proposition 4.7, then (W), and with it Theorem 1.3, loses its proof.
*Fix:* "Lemmas 4.2 to 4.5 and the paragraph after Lemma 4.4 are still needed for Section 6; only Lemma 4.6 and Proposition 4.7 would no
longer be needed."

**S2. SpecUpper.lean l. 25-31 (`stmt_upper_cor`): the text does not say what `diam` means for a disconnected graph.** Mathlib's `diam` is
then 0, and all three inequalities hold trivially. `stmt_upper` excludes this case, but the file explains only `ediam`; the headers of
`Spec` and `SpecMono` do explain `diam` for their statements.
*Fix:* add to the docstring: "Mathlib's `diam` is `0` for a disconnected graph; by `stmt_upper` the graph is connected, so `D` is the usual
diameter."

**N1.** Proof text l. 4-5: "Not yet in Lean, not yet read by an independent reader" is out of date.

**N2.** Proof text l. 32 (also l. 40, 49): the count of pairs uses that the two neighbours of a position are different. This is true because
n >= 4; say so.

**N3.** Proof text l. 11-13: the computation gives more than the text states, namely D <= (k-2)/m + 4. For k >= 2 the bound itself equals
2*floor((k-2)/(2m)) + 4, a simpler form without nested rounding of k.

**N4.** Upper.lean l. 15: "at most `b - m` elements" is false for b < m. Write `max {0, b - m}`, as in the docstring of `step`. The same
applies to `k - |X|` in l. 156-157 (`exists_nbr`).

**N5.** Upper.lean l. 530-531 (`reach`): "a vertex contained in one class is at distance at most `T`" can be read as "every vertex"; write
"some vertex". L. 551 (`exists_class`) can be read as one vertex lying in both classes; write "Each of the two classes contains a vertex."

**N6.** Upper.lean l. 184-186 (`step`): `c` is not introduced; add "for `c = 0, 1`". SpecUpper.lean l. 20: `a` and `m` are not introduced;
add "with `a = ⌊k/2⌋` and `m = ⌊r/2⌋`".

**N7.** Upper.lean l. 596: `m` and `hm` are never used in `upper`; delete the line. L. 1: nothing from `Conn` or `Lift` is used, so
`import SGDiam.Mono.Lower` should be enough (not compiled).

**N8.** To update when the note changes: `SGDiam/Spec.lean` l. 27-35 lists Theorem 4.8 as not formalized and does not name `SpecUpper`. In the
note, the old constants or the old method appear at l. 32, 58, 74 and 244-256, and the formula 3k/(r+2) at l. 456.

## A. Paper proof

All steps were re-derived. The points asked about:

- **Count |N| + |I| = 2b.** n >= 4, so the two neighbours of a position are different. For even n they lie in the other class, also across the
  seam (n-1 is odd). For odd n the only adjacent pair inside a class is {0, n-1} in Ev. I tried the lemma on explicit vertices for
  n = 4, 5, 6, 7, 8, including k = 1.
- **Odd r, case (a), P = Od.** N, u n Ev and, if N misses both 0 and n-1, one more position are disjoint subsets of Ev, which gives
  |I| >= b-m. Otherwise |I| >= b-m-1, and z makes up the difference: z is not in I, its only neighbour in Od lies in B, and I' contains only
  one of 0, n-1. Correct, also for b = 0.
- **Odd r, case (b), P = Ev.** |N| + |I| = 2b-d, |N| <= b+m, |R| = k+m-b+d, and R never contains both 0 and n-1. Correct.
- **u'.** The part taken from P has at most |P \ B| (or |R|) elements, with equality if b >= m (or b >= m+d), so u' has k elements. It is
  independent because both of its parts are, and elements of I (or I') have no neighbour in P outside B. It is disjoint from u because its
  part in P avoids B and the elements of I (or I') have a neighbour in u.
- **b < m.** Covered: no element of I is used, and P \ B (or R) has at least k elements.
- **Last step.** Correct. Od, Ev \ {n-1} and, for even r, both classes are independent with k+m elements.
- **Consequences.** Correct, including strictness (2a <= k and 2/m > 0, a = floor(k/2)) and 2/(r-1) <= 3/r for r >= 3.
- **3k/(r+2) + O(1).** The claim is correct. As k grows with r fixed, the formula needs 3/(r+2) <= 1/m, that is r <= 4 for even r and r <= 7
  for odd r. So it fails for r = 6 and every r >= 8. The example k = 240, r = 6 (82 against 90) is right.
- **Remark 1.** Correct. For every neighbour u', |u' n Q| >= |u n P| - m holds for both choices of P, so min(|u n Ev|, |u n Od|) drops by at
  most m per step; the lemma gives the other direction.
- **Status line.** The graphs with r = 2..7, k <= 8, n <= 19 have 11,796 vertices in total (recomputed by hand), and 2 * 11,796 = 23,592, one
  step for each choice of P. 3,960 = 11 * 180 * 2 matches the two recorded runs. I did not repeat the computations.

## B. Statement

Yes, both say what the paper theorem and its consequences say.

- `SG (2*k+r) k` has the independent k-subsets of the cycle on 2k+r positions as vertices, adjacent when disjoint. The extra condition
  `U ≠ W` matters only for k = 0.
- With a = floor(k/2), (a + m - 1)/m is ceil(a/m), because r >= 2 gives m >= 1: the subtraction is not cut off and there is no division
  by 0. The hypothesis r >= 2 is necessary: for r = 1 the right-hand side would be 2, but D = k.
- The right-hand side is a natural number cast to `ℕ∞`, so `stmt_upper` includes connectedness. The vertex set is not empty (`exists_fam`).
- The three inequalities of `stmt_upper_cor` are the stated strict ones multiplied by r or r-1, both positive; r-1 is not cut off.
- `stmt_upper_cor` is not protected by itself (S2). `upper` protects it (as does `ediam_ne_top` in `Conn.lean`), and its proof uses `upper`.

## C. Lean proof and paper proof

`Upper.lean` follows the paper: even r in l. 214-259; case (b) in l. 287-405, split by d; case (a) in l. 406-526, split by whether 0 or n-1
lies in N; the walk in `reach`; the last step in `class_dist`. Differences, all harmless:

1. `Nb` contains neighbours in both classes, the paper's N only those in Q. For P = Ev and d = 1, Lean has |Nb| + |Bo| = 2b and
   |Nb| <= b+m+1, the paper |N| + |I| = 2b-1 and |N| <= b+m. Both give |I| >= b-m-1.
2. The paper takes exactly max(0, b-m) elements of I (max(0, b-m-d) in case (b)). Lean takes a k-subset of X ∪ Bo (∪ {z}), where X is the
   paper's P \ B or R, that contains X or is contained in X (`exists_nbr`).
3. `step` has no lower bound on r, and `reach` is an induction on T.
4. For 3k/r + 4 and odd r, Lean adds D <= k+2 to (r-1)D < 2k + 4(r-1); the paper uses 2/(r-1) <= 3/r.

The documentation is accurate except for S2 and N4-N6. Build: `RESULTS.txt` reports rc=0 for both files, both `.out` files are empty, and the
sources were last modified (09:25:52) before the build started (09:25:55). I did not compare hashes, and the axiom report was not available.

## D. Small cases

| (k,r) | n | D | bound | how D was found |
|---|---|---|---|---|
| (1,2) | 4 | 1 | 2 | complete graph |
| (2,2) | 6 | 2 | 4 | two intersecting vertices leave 3 positions, which contain a non-adjacent pair |
| (1,3) | 5 | 1 | 2 | complete graph |
| (2,3) | 7 | 2 | 4 | same argument, 4 positions left |
| (3,2) | 8 | 3 | 4 | all 16 vertices; for example {0,2,4} and {0,3,5} have no common neighbour |

The bound is never wrong or vacuous here, but never attained. It also holds for every entry of Table 1 of the note, always with a difference
of at least 1.

## E. Anything else

**A stronger bound from the same lemma: D <= 2*ceil(k/(2m)) + 1 for all k >= 1, r >= 2.** (Proved by hand here; not checked by Lean or
computer.)

*Proof.* Let L = ceil(k/(2m)). Name the two vertices so that |u n Ev| <= |v n Ev|. Then x = |u n Ev| and y = |v n Od| satisfy
x + y <= k <= 2Lm. Let s = min(2L-1, floor(x/m)) and t = 2L-1-s. Apply the lemma s times from u, starting with P = Ev, and t times from v,
starting with P = Od. As s+t is odd, both walks end at the same class P, with last vertices u', v' such that
|u' n P| + |v' n P| <= max(0, x-sm) + max(0, y-tm). This is at most m, because 0 <= x-sm <= m and (x-sm) + (y-tm) <= 2Lm - (2L-1)m = m.
So P (without n-1 if r is odd and P = Ev) has at least k elements outside u' and v', and any k of them form a common neighbour. Hence
d(u,v) <= s+t+2 = 2L+1.

- This is 2T+1, one less than the stated bound, unless k = 1 mod 2m; then it is 2T+3 and the stated 2T+2 is better.
- It gives D < k/m + 3, so every constant 4 in the consequences becomes 3. For even r it reads D <= 2*ceil(k/r) + 1.
- By Table 1 of the note it is attained at (k,r) = (8,4), (16,4), (11,6), (12,6), (17,6) and (12,7).
- In Lean, `reach` (keep the remaining number of elements), `class_dist` (allow up to m elements in total) and `upper` would change; `step` stays.

Other remarks:

- The hypothesis k >= 1 is not needed for truth (k = 0 gives one vertex), but it is the paper's range. I found no misleading names.
- For odd r and u containing 0 or n-1, case (b) proves the stronger |u' n Od| <= max(0, b-m-1), which the lemma does not state. It is the
  natural starting point for Remark 3.
- If the note compares the new bound with known ones: k-r+1 from [LPTV] is still smaller in some cases, for example (8,4): 5 against 6 and
  (10,4): 7 against 8. Theorems 1.1 and 1.3 are better for r = 2 and 3.
