# Follow-up audit: the response to the first report, Proposition 4.1, the additions for Section 1, and the regenerated README

Date: 2026-12-24

## Verdict

**SOUND WITH FIXES.**

- Every new statement says what the note says: Proposition 4.1, the two statements of Section 1, Lemma 5.1 and Lemma 4.2 for `r = 3`. No statement or definition has to change.
- One item blocks the release: `SGDiam/Mono/Cases.lean` has no successful compile on record. The development build failed there, at the proof of `compare`. The file was corrected during this review, but I found no build of the corrected version (B1).
- One README paragraph has to be corrected (S1). The other findings are small.
- All findings of the first report are resolved, except that the full build promised for N11 is still to come.

## Scope and method

This was a read-only review with `cat`, `sed -n`, `grep`, `diff`, `wc` and `ls` (and `head` to cut long listings). I built and ran nothing. I read in full `SpecLower`, `Mono/Prop41`, `SpecMono`, `SpecR3`, `Mono/R1`, `Mono/Cases`, `Mono/Lift`, `Mono/Thm12`, the root, the axiom check, `lakefile.toml`, the README draft and the response. In `R3/Model`, `Mono/Lower`, `Mono/Near` and `Spec` I read every changed part.

I did not hash files. The state reviewed is identified by modification times: README at 08:21:21 UTC; `Mono/Cases.lean` 08:26:51; the other changed files between 08:18:59 and 08:20:05. The development build started at 08:20:37, after all changes except the last one to `Cases.lean`.

No statement that the first report reviewed has changed.

## Findings

### Blocking

**B1. `SGDiam/Mono/Cases.lean` has no successful compile on record.**
- In the development build, `Cases` returned 1: `Cases.lean:36:30: error: omega could not prove the goal`. This was the case `k % 4 ≠ 2` of `compare`.
- The axiom check returned 1 as well. It reports `SGDiam.Mono.cycle` and `SGDiam.Mono.compare` as unknown constants, so 31 of the 33 lines were printed.
- The other 16 files returned 0 with empty output. The 31 printed lines are all `[propext, Classical.choice, Quot.sound]`; they include `IsP.free`, `liftV_adj`, `liftV_injective` and `prop41`.
- The statement is not at fault. `stmt_compare` is true for every `k` (see the table below); `omega` is not complete for this goal. The current version splits into the four residues of `k` modulo 4 first. That is the right repair, but I found no build record for it.
- The root module returned 0 although `Cases` had failed, because an object file of an older `Cases` was still present. The axiom lines for `r1` and `conj1_cases` in that record therefore belong to the older version.

Needed: one build from an empty object directory in which every file returns 0 and the axiom check prints 33 lines without an error. Then B1 is closed. Until then README:76–79 and README:100–101 claim more than the record shows. Compare the line for `compare` with README:101: the proof is pure arithmetic, so it may list fewer axioms, and then "reports at most" would be correct.

### Should fix

**S1. The Review section does not describe the review of version 2 correctly.** README:245–247.
- It names one report for "the modules added in version 2, the changed docstrings and this README". The first report excludes `SpecLower` and `Mono/Prop41` (its N12). It was written before `r1_cycle`, `cycle`, `compare`, `liftV_injective`, `IsP.free` and the present README existed. These are covered by this second report. The README should name both reports and both responses, and say which covers what.
- It says that the report "refers to the note and to the build records by neutral descriptions". The report as written names internal build folders, so the sentence is true only of an edited copy. The three reports released with version 1 are edited copies too. For example, the released `AUDIT_1.md` replaces paths and rewrites the passage on the recomputation that was not run. The README does not say so. In the comparisons I made, no finding or verdict was changed, but a reader who is told that the reports are independent should know that they were edited.

Suggested: "The modules added in version 2 were reviewed in `audits/AUDIT_4.md` (Theorems 1.2 and 1.3, `r1`, connectivity) and `audits/AUDIT_5.md` (Proposition 4.1, `cycle`, `compare`, the additions for Lemmas 4.2 and 5.1, and this README), each with a response. In the published copies of all reports, internal paths, folder and machine names, and passages about local working conditions were replaced or shortened; findings and verdicts were not changed." Use the last clause only if it holds for every copy.

### Nits

**N1. "The statements of Section 1" is too broad.** `Spec.lean:33`, `Mono/Cases.lean:6`, README:18–19. Section 1 also quotes results that are not formalized: the diameters 2, 3 and 4 for `r ≥ 2k - 2`, `k - 2 ≤ r ≤ 2k - 3` and `r = k - 3`, the interval `[4, k - r + 1]` for `3 ≤ r ≤ k - 4`, and the chromatic number. README:7 has the right wording: "the statements of Section 1 on `SG(2k+1,k)` and on equation (1)". One could also add the quoted results to README:200.

**N2. The list in `Spec.lean:27–32` is shorter than the README's.** It omits the computation at the end of Section 6 (README:209) and the cases of Conjecture 1 decided by computed values (README:200; `SpecMono.lean:18–19` mentions them). Add them, or refer to the README.

**N3. More of Lemma 4.2 is proved than the documentation says.** README:206, `Spec.lean:28–29`. For every `n`, `card_free` gives `|F(v)| = n - 2k`, and `eq_of_dbl` (`DrumIso.lean:558`) says that a vertex with at least one free edge is determined by its free edges. So for general `r` only the odd differences and the converse are missing. For `r = 3`, `IsP.unique` states the uniqueness for a triple of integers; `eq_of_dbl` is the version for the set of free edges. Optional.

**N4. Small documentation points.**
- `Prop41.lean:45`: "The number of common elements of `u` and the end of a walk" does not say what is proved. Suggested: "Bounds for `|u ∩ v|` at the end `v` of a walk of length `2m` or `2m + 1` from `w`, if `k ≤ |u ∩ w| + j r` or if `|u ∩ w| ≤ j r`."
- `R1.lean:7–9`: "so the free edge identifies the graph with the cycle" follows `free_step`, which gives only one direction. The other direction needs `eq_of_free` and `adj_rot_one`: a vertex whose free edge is the next one is the rotation by one position.
- `SGDiam.lean:24`: add "for `k ≥ 2` and `r ≥ 1`".
- README:21–22: "(the numbers of version 2 of the note)" should also mention the list of what is not formalized, which changed in `Spec.lean`.

## The new statements

| Lean | Note | Comparison |
|---|---|---|
| `stmt_prop41`: `k ≥ 2`, `r ≥ 1`, `(k + r - 2) / r + 1 ≤ D(SG(2k+r,k))` | Proposition 4.1 | Same. For `k ≥ 2` nothing is truncated, and `(k + r - 2) / r = ⌈(k-1)/r⌉`. |
| `stmt_r1_cycle`: `k ≥ 1`, a bijection `e` onto `Fin (2k+1)` with `u ~ v` exactly when `e u`, `e v` are consecutive | Section 1, `SG(2k+1,k) = C_{2k+1}` | Same. As `2k + 1 ≥ 3`, the relation is the cycle and has no loops. |
| `stmt_compare`: for every `k` | Section 1 | Same. For `k = 4q, 4q+1, 4q+2, 4q+3` the two values are `3q, 3q`; `3q+1, 3q+1`; `3q+1, 3q+2`; `3q+3, 3q+3`. |
| `liftV_adj`, `liftV_injective` | Lemma 5.1 | Same for the last position. The choices `c`, `c'` are arbitrary, so every assignment is covered. The image is a vertex by the type of `liftV`. |
| `free_iff`, `IsP.free`, with `exists_tri`, `exists_isP`, `IsP.unique`, `card_free` | Lemma 4.2, `r = 3` | Same: three free edges, odd differences, uniqueness, and a vertex for every such triple. |

`dvd_wrap`, `free_rot` and `adj_rot_one` are auxiliary, and their statements are correct.

**Proposition 4.1 in detail.**
- `both_step`: for adjacent `w, w'`, the sets `u ∩ w` and `u ∩ w'` are disjoint subsets of `u`, and exactly `n - 2k = r` elements lie outside `w ∪ w'`. So `k - r ≤ |u ∩ w| + |u ∩ w'| ≤ k`.
- `walk_counts`: the induction alternates correctly between the two kinds of bounds. With `w = u` and `j = 0` it gives `k ≤ |u ∩ v| + m r` for length `2m` and `|u ∩ v| ≤ m r` for length `2m + 1`.
- The number of common elements: let `q = ⌈(k-1)/r⌉`, `a = ⌊(q-1)/2⌋` and `s = a r + 1`. Since `(q - 1) r ≤ k - 2`, we have `s ≤ k - 1`, so `exists_pair` applies. A walk of length `2m ≤ q` would need `k ≤ (q - 1) r + 1 ≤ k - 1`. A walk of length `2m + 1 ≤ q` would need `a r + 1 ≤ a r`. Both are impossible, so the distance is at least `q + 1`.
- The choice is the best possible for this argument. By the formula of Valencia-Pabon and Vera quoted in the note, two vertices with `s` common elements are at distance exactly `q + 1` in the Kneser graph.
- Use of `diam`: the bound is proved for `ediam` and transferred with `ediam_ne_top`. A lower bound of at least 2 for `diam` is false for a disconnected graph, so here the convention cannot make the statement trivially true.
- The theorem of Valencia-Pabon and Vera is not used, and there is no named input.

## The README

- The parts that describe version 1 (the drum model, the isomorphism, the finite claims, the computations) have the same words as the released README of version 1. The only differences are the numbers 7.1 and 7.2 and the sentence on the axiom check.
- The new parts agree with the Lean sources: the ranges of `k` and `r`, Conjecture 1, Proposition 4.1, the lower bounds with `r ≥ 1`, and the attribution of `connected`.
- "Not formalized" is accurate. N1 and N3 suggest small improvements.
- Remaining corrections: S1, N1, the last point of N4, and the confirmation in B1.

## Findings of the first report

- **S1**: resolved. `r ≥ 1` was added in every place listed, and I found no other place where it is missing and needed.
- **S2**: resolved. `liftV_injective` is proved (`Lift.lean:121`), and `Lift.lean:10–13` and README:158–159 describe what is covered.
- **S3**: resolved. `r1_cycle` compiles in `R1.lean`. The theorem `cycle` is one line in `Cases.lean` and depends on B1.
- **N1**: resolved. `IsP.free` (`Model.lean:252`); `exists_isP` uses `free_iff`.
- **N2**: resolved. `SpecMono.lean:18–19, 30–31`; README:73–75, 200.
- **N3**: resolved. README:38–39 and 76.
- **N4**: resolved. `Spec.lean:28–30`, `Model.lean:26–27`, README:149–151 and 206–207.
- **N5**: resolved. `Near.lean:12–19` and 280 agree with the proof.
- **N6**: resolved. `Lower.lean:152`.
- **N7**: resolved. `Thm12.lean:7–11`, README:162–163.
- **N8**: resolved. README:32–34 and 172–173.
- **N9**: resolved. `SpecR3.lean:8–9`, README:65–66.
- **N10**: no change was needed.
- **N11**: partly resolved. `lakefile.toml` has version 2.0.0. The full build is still to come; B1 shows why it must start from an empty object directory. For the Review section see S1 above.
- **N12**: resolved. Root import, axiom check, both lists and README:82–83, 177–184.
