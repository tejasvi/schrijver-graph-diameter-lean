# Audit: Theorems 1.2 and 1.3 in the Lean formalization of "Diameters of Schrijver graphs", version 2

Date: 2026-12-24

## Verdict

**SOUND WITH FIXES.** There are no blocking findings.

- `stmt_r3_bound`, `stmt_conj1_r2`, `stmt_thm12`, `stmt_conj1_cases` and `stmt_r1` say what Theorems 1.3 and 1.2, the introduction and Section 1 of the note say. None of them holds for a trivial reason.
- The intermediate lemmas match Lemmas 5.2, 5.4 and 6.1–6.4. Of Lemmas 5.1 and 5.3 only the parts that the proof needs are proved, and these parts suffice.
- All fixes concern documentation strings and the README. No Lean statement, definition or proof has to change.

## Scope and method

This was a read-only review. I did not write the code, and I did not build it or run Lean. Besides `cat`, `sed -n`, `grep`, `diff`, `wc` and `ls`, I used `awk`, `sort`, `uniq`, `cut`, `head`, `tail`, `date` and `sha256sum`, only to print, list and hash files. I read the note, the request, the draft README, `SGCrit/Spec.lean`, `SGCrit/Basic.lean`, all new modules, all changed modules and `Rot.lean` in full, and `DrumSpec`, `IsoSpec`, `Thm11` and `DrumIso` as far as the new part depends on them. I found no Mathlib source to read. I therefore took the meaning of `edist`, `ediam`, `diam` and `Connected` from general knowledge of the library and from the lemmas the code uses (`ediam_le_iff`, `edist_le_ediam`, `connected_iff_ediam_ne_top`, `edist_le`).

State reviewed:

- Note: sha256 `b064d99d…`, as in the request. README draft: sha256 `7b46ca1c…`.
- Every Lean file named in the request has the sha256 of its last compile: `SpecR3` in development build 5; `Main`, `Count`, `Near`, `Lift`, `Lower`, `Conn` and all of `R3/` in development build 6; `Spec`, `SpecMono`, `R1`, `Thm12`, `Cases`, the root and the axiom check in development build 7. These compiles returned 0 with empty output.
- The axiom report in development build 7 has 27 lines. Each one is exactly `[propext, Classical.choice, Quot.sound]`.
- There is no `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by` or `extern` in the library.
- Compared with version 1, only `Spec`, `Main`, the root and the axiom check changed. In `Spec` and `Main` only documentation changed, as README:18–20 says.
- `SGDiam/SpecLower.lean` and `SGDiam/Mono/Prop41.lean` appeared during the review (08:08 UTC). They are not in the request and are not part of this audit; see N12.

## Findings

### Blocking

None.

### Should fix

**S1. Several documentation strings and one README sentence omit `r ≥ 1`, and without it they are false.**
The Lean statements are right: `stmt_conj1_cases` has `1 ≤ r`, and `three_le_ediam` and `four_le_ediam` have `2 * k + 1 ≤ n`. At `r = 0` the package itself proves the opposite. `ediam_two_mul` gives `D(SG(2k,k)) ≤ 1` and `r1` gives `D(SG(2k+1,k)) = k`, so for `k ≥ 2` the diameter increases from `r = 0` to `r = 1`, and `D(SG(2k,k))` is not at least 3. The note states Conjecture 1 "for `r ≥ 1`".

| Place | Now | Suggested |
|---|---|---|
| `SpecMono.lean:7` | "is non-increasing in `r`" | "is non-increasing in `r` for `r ≥ 1`" |
| `SpecMono.lean:8` | "for `r ≤ 2`" | "for `1 ≤ r ≤ 2`" |
| `SpecMono.lean:11` | "if `1 ≤ r ≤ 2` or `k ≤ 3r + 4`" | "if `r ≥ 1` and (`r ≤ 2` or `k ≤ 3r + 4`)" |
| `SpecMono.lean:27–28` | "`r ≤ 2`, or `k ≤ 3r + 4`" | "`r ≥ 1` and (`r ≤ 2` or `k ≤ 3r + 4`)" |
| `SpecR3.lean:11` | "is non-increasing in `r`" | "is non-increasing in `r` for `r ≥ 1`" |
| `SGDiam.lean:20` | "the same for `r ≤ 2`" | "the same for `1 ≤ r ≤ 2`" |
| `Mono/Cases.lean:6, 34` | "for `r ≤ 2` and for `k ≤ 3r + 4`" | add "(`r ≥ 1`)" |
| `Mono/Lower.lean:6–10` (header) | "`n = 2k + r`" | "`n = 2k + r`, `r ≥ 1`" |
| README:158–161 | "Let `u, v` be vertices of `SG(2k+r,k)`" | "Let `r ≥ 1`, and let `u, v` be vertices of `SG(2k+r,k)`" |

README:71–73 states the range correctly.

**S2. README:150 says that `Lift.lean` "proves Lemmas 5.1 and 5.2", but Lemma 5.1 is proved only in part.**
Lemma 5.1 says that `λ_c` is an *injective* homomorphism, for every `z` and every choice `c`.
- Proved: the image of a vertex is a vertex (`liftV`, `phi_indep`), and images of adjacent vertices are adjacent for any choices (`liftV_adj`). Both are for the last position `z = n - 1`; the other positions are reduced to it by a rotation inside `edist_le_of_merge`.
- Not stated: the injectivity of `A ↦ liftV (c A) A`. `phi_injective` and `phi_eq` are about positions, not vertices. The lists of what is not formalized (README:190, `Spec.lean:30–31`) do not mention this. Nothing uses it.

Fix, either:
- write "proves Lemma 5.2 and the homomorphism part of Lemma 5.1 (for the last position; the others follow by rotation)" and add "the injectivity in Lemma 5.1" to both lists; or
- add the lemma `liftV c A = liftV c' A' → A = A'`, which follows from `phi_eq`.

**S3. `SG(2k+1,k) = C_{2k+1}` is not proved, and the "Not formalized" list no longer says so.**
The note states it twice in Section 1. The released README of version 1 mentioned it under "Not formalized" (its line 127); the new README dropped that entry because `r1` now proves the diameter. `R1.lean:7` states "`SG(2k+1,k)` is a cycle of length `2k + 1`" without saying that it is not proved. The file proves the ingredients (`free_card`, `eq_of_free`, `free_step`) and the two bounds for the diameter, but no isomorphism.
Fix: add to README:180 ff. and to `Spec.lean:27–33` "that `SG(2k+1,k)` is the cycle `C_{2k+1}` (Section 1); only its diameter is proved (`r1`)". In `R1.lean:7` add "(not proved here as an isomorphism)".

### Nits

**N1. No theorem says that the free edges of `v` are `a, b, c` when `IsP v a b c`.** `Model.lean:149–153`, README:139–142. The definition describes the elements of `v`. The link to the free edges is proved only inside `exists_isP` (`hfree`, `Model.lean:238`) and, in the other direction, inside `exists_tri`. It is true (see C), but "this is Lemma 4.2 for `r = 3`" relies on it. Suggested: export a lemma `IsP v a b c → ∀ i, (i ∉ v.1 ∧ cycSucc i ∉ v.1) ↔ (i = res k a ∨ i = res k b ∨ i = res k c)`.

**N2. "All cases of Conjecture 1 proved in the note" is slightly too strong.** README:71, `SpecMono.lean:27`. The introduction adds finitely many cases decided by the values in Section 7. By Table 1 these are `r = 3`, `14 ≤ k ≤ 24` and `r = 4`, `17 ≤ k ≤ 20`; the value `D(SG(54,25)) = 12` adds `r = 3`, `k = 25`. Lean does not cover them, and README:194–196 says so only indirectly. Suggested: "The cases of Conjecture 1 that follow from Theorems 1.1–1.3".

**N3. The README never states Conjecture 1.** It defines equations (1) and (2) at README:34–39 but only names Conjecture 1 (README:6, 68, 71, 164). Suggested, after line 38: "Their Conjecture 1 says that `D(SG(2k+r,k))` is non-increasing in `r` for `r ≥ 1`." The bullet "The case `r = 1`" (README:74) gives the value for `r = 1`, not that case of the conjecture; "The value for `r = 1`" would be clearer.

**N4. "Lemmas 4.4 and 4.5 … proved for `r = 3`" covers only special cases.** README:188–189, `Spec.lean:29–30`, `Model.lean:26`. `adj_step` is the paragraph after Lemma 4.4, without vanishing or created lumps. The three `adj_lump` lemmas are Lemma 4.5 (2) for `d = 1` and `d = 3`; for `r = 3` the lemma also allows `d = 5`. The phrase "in the form used in Section 6" covers this, but it would be clearer to write "for `r = 3` only the cases used in Section 6 are proved: the paragraph after Lemma 4.4, and Lemma 4.5 (2) for `d = 1` and `d = 3`".

**N5. Imprecise descriptions in `Near.lean`.**
- Lines 12–13: the walk of `near4` goes through `E ∪ (V-letters)`. The set used is `E` with the `V`-letters that are neither ends nor in `S`, and similarly for `U`. `E` with all `V`-letters is not independent.
- Lines 15–16: "`S` contains the letters next to an `E`". If `k - s` is at most the number of ends, `S` is only a subset of the ends.
- Line 277: the docstring of `cnt_deep`, "The number of deep letters of type `U`", should be "A lower bound for the number of deep letters of type `U`".

**N6. `Lower.lean:151`.** The docstring of `exists_short` says "with `m ≤ 3`", but the lemma has no such hypothesis. Delete the phrase.

**N7. The outline in `Thm12.lean:7–9` skips three steps.** `edist_le_of_merge` gives `max 2 D`, which equals `D` only by `two_le_ediam` (`k ≥ 2`). The case `k = 1` and the case `s = 0`, which is the first claim of Lemma 5.4 (1), are treated inside `thm12_ediam`. README:152–153 also attributes all of Lemma 5.4 to `near2`, `near3` and `near4`.

**N8. Connectivity in the README.** README:163 says that `Conn.lean` proves connectivity. It proves `ediam_ne_top`; the theorem `connected` is in `Thm12.lean`. README:30–32 mentions only the inequalities of Theorems 1.2 and 1.3, but the case `r = 1` in `conj1_cases` needs connectivity too. `connected` covers it, so "the inequalities between diameters" would be accurate.

**N9. `ediam` and the empty graph.** `SpecR3.lean:8–9`, README:64–65. "`⊤` for a disconnected graph" assumes a nonempty vertex set; on an empty one `ediam` is `0`. The vertex set is nonempty here (`connected`), so one could add "(the vertex set is nonempty)".

**N10. Names.**
- `Mono.Merge` (a position of the cycle) and `R3.merge` (two particles) are unrelated.
- `AllBad` is the conjunction of (F), (J) and (L), not the note's definition of all-bad. `Count.lean:10–11` and `108` say so.
- `express` is Lemma 6.1; in the LaTeX source the label `lem:express` belongs to Lemma 4.6.

No change is needed.

**N11. Release housekeeping.** `lakefile.toml:2` still says `version = "1.0.0"`. `Spec` was recompiled in development build 6 and development build 7 without the unchanged modules that import it. That is harmless, since only documentation changed, but the release should record one full build from an empty olean directory in the new build order. The "Building" and "Review" sections are known to describe version 1.

**N12. Files added during the review.** `SpecLower.lean` and `Mono/Prop41.lean` compile (development build 8, same hashes) but are not imported by the root and not in the axiom check. If they are released:
- import them in `SGDiam.lean`, and add `#print axioms SGDiam.Mono.prop41` (28 lines instead of 27, README:93);
- remove Proposition 4.1 from the lists at README:188 and `Spec.lean:29`, and describe it in the README.

I checked only the statement. `stmt_prop41` agrees with Proposition 4.1: the range is `k ≥ 2`, `r ≥ 1`, and there `(k + r - 2) / r = ⌈(k-1)/r⌉` without truncation.

## Answers

### A. Statements

| Lean | Note | Comparison |
|---|---|---|
| `stmt_r3_bound`: `k ≥ 1`, `(SG (2k+3) k).ediam ≤ 2k/3 + 1` | Theorem 1.3, first part | Same. `/` is the floor. Stated for `ediam`, so it is stronger than for `diam`. |
| `stmt_conj1_r2`: `k ≥ 1`, `D(SG(2k+3,k)) ≤ D(SG(2k+2,k))` | Theorem 1.3, second part | Same. |
| `stmt_thm12`: `k ≥ 1`, `r ≥ 2`, `k ≤ 3r + 4` | Theorem 1.2 | Same. `1 ≤ k` is the note's standing assumption `n ≥ 2k ≥ 2`. |
| `stmt_conj1_cases`: `k ≥ 1`, `r ≥ 1`, `r ≤ 2` or `k ≤ 3r + 4` | Introduction | Same. `k ≤ 3r + 4` is `r ≥ (k-4)/3`. |
| `stmt_r1`: `D(SG(2k+1,k)) = k` and `D(SG(2k+1,k)) = D(SG(2k+2,k)) + k/4` | Section 1 | Same. The sum avoids natural-number subtraction. |

- In every inequality the step is from `r` to `r + 1`, as in the note. The shift from `{1, …, n}` to `Fin n` does not affect these statements.
- The introduction's "for all `r ≥ 1` when `k ≤ 13`" follows by arithmetic, since `3r + 4 ≥ 13` for `r ≥ 3`. The ranges it quotes from LPTV (`k ≤ 7` and `r ≥ k - 4`) are contained as well.
- Not covered: the finitely many cases decided by computed values (N2).
- Lean contains more than the note in two respects. It proves connectivity for `n ≥ 2k ≥ 2`, including `r = 0`. It also proves `D(SG(2k+1,k)) = k`, which the note quotes from LPTV.

### B. Vacuity of `diam`

There is no vacuity.
- `stmt_connected` holds for all `n ≥ 2k ≥ 2`, which contains every graph in the statements. `Connected` includes that the vertex set is nonempty; the proof exhibits `{0, 2, …, 2k-2}`. As the graphs are finite, `ediam` is finite and `diam` is the usual diameter on both sides.
- `r3_bound` bounds `ediam` by a natural number, so the left side of `stmt_conj1_r2` is a genuine diameter.
- `thm12` is derived from the inequality between extended diameters (`thm12_ediam`) and `ediam_ne_top`. The convention `⊤ ↦ 0` is never used.

### C. The model for `r = 3`

`IsP v a b c` is equivalent to "`a < b < c < a + n` with odd gaps, and the free edges of `v` are `a, b, c` modulo `n`".
- For `w` in the window `(a, a + n]`, `Elt` selects exactly `a+2, …, b-1`, then `b+2, …, c-1`, then `c+2, …, a+n-1`. These are the elements in the proof of Lemma 4.2. The points `b`, `c` and `a + n` are excluded by parity because the gaps and `n` are odd.
- None of `a, a+1, b, b+1, c, c+1` (mod `n`) lies in `v`, and `card_free` gives exactly three free edges. So they are `a, b, c`. This link is not a separate theorem (N1).
- `adj_step` is (W). That the moved triple is again a `Tri` means exactly that no two particles at distance 1 move towards each other, including the pair `c`, `a + n`.
- `adj_lump1` is Lemma 4.5 (2) for `d = 1`. `adj_lump3` leads to `Π_{q+3} ∖ {q+2}` (particles `q+3, q+1, q+2`), and `adj_lump3'` leads to `Π_{q-3} ∖ {q-1}` (particles `q-3, q-2, q-1`). Together they are (P).
- `merge`, `express`, `walk3` and `exists_walk` are Lemmas 6.2, 6.1, 6.3 and 6.4, with the same parity, `2T` and `3T` conditions. The split into `core` and `equal_gaps` is exhaustive. Where the note uses a reflection, `core` treats both parities.

### D. Theorem 1.2

Notation: `N = 2k + r + 1`, `ρ = N - 2k = r + 1`, `s = |u ∩ v|`. By `cnt_out`, the number of `E`'s is `ρ + s`.

| Lean hypothesis | Meaning | Note |
|---|---|---|
| `near2`: `k ≤ cnt Out` | `s ≥ k - ρ` | Lemma 5.4 (1), second claim |
| `near3`: `2 * cnt Both ≤ cnt Out` | `s ≤ ρ` | Lemma 5.4 (2); `s = 0` is also allowed |
| `near4`: `cnt Only + 2 * (u.card + v.card) ≤ 2 * N` | `k - s ≤ 2ρ` | Lemma 5.4 (3) |

- `Merge w y` is the note's "mergeable at `z = y + 1`". As `y` runs over `Fin N`, so does `z`.
- `AllBad` is exactly (F), (J) and (L). In (L), a two-letter block has an `E` on each side because a `B` has only `E` neighbours, so `noEUVE` and `noEVUE` express it.
- One direction of Lemma 5.3 suffices. If `u` and `v` have no common merging position, `allBad_of_no_merge` gives (F), (J) and (L), and `near2`–`near4` need nothing else. The converse would only show that these pairs are the only ones not handled by lifting.
- The counting in `Lower.lean` is correct. Vertices with `1 ≤ s < k` common elements are different and not adjacent. A common neighbour lies in the complement of `u ∪ v`, which has `r + s` elements. The inner vertices of a walk of length 3 are disjoint and avoid `u ∩ v`, so `2k ≤ n - s`.
- The ranges are the right ones. `n + 1 < 3k` is `r ≤ k - 2`, and `2n + 2 ≤ 5k` is `k ≥ 2r + 2`. In `thm12_ediam` the first bound is used only when `k > ρ + s ≥ r + 2`, and the second only when `s ≥ r + 2`, hence `k ≥ 2r + 4`. In that last case `k ≤ 3r + 4` gives `k - s ≤ 2r + 2 = 2ρ`, as `near4` needs. The note uses its bounds in the ranges `r ≤ k - 2` and `k ≥ 2r + 4`.

### E. Documentation

- All theorem, lemma, equation, corollary, conjecture, table and section numbers in `SGDiam/` and the root module agree with the text of version 2 that was reviewed. No number of version 1 is left. (The numbers in `SGCrit/` refer to the other note, as README:203–206 explains.)
- Every "with no named input" is accurate. The new theorems have no hypotheses beyond the ranges of `k` and `r`. `conj1_r2` and `r1` use `thm11_all`, which has no named input either.
- Every declaration named in the README exists and has the content described, apart from S2 and N8.
- Described as formalized but not proved in full: Lemma 5.1 (S2). Missing from the "Not formalized" lists: the injectivity in Lemma 5.1 (S2) and `SG(2k+1,k) = C_{2k+1}` (S3). `Spec.lean` also omits the computation at the end of Section 6, which README:191 lists.
- The remaining inaccuracies are S1 and N1–N9.

### F. Anything else

- Hypotheses: `thm12_ediam` uses `2 ≤ r` only as `1 ≤ r`, so the proof would also give `r = 1`, `k ≤ 7`. The statement follows the note, and `r = 1` is covered by `conj1_r1`. `near2` uses only (F). No hypothesis makes a statement trivial.
- Encoding: I found no proof that relies on an accident of the encoding. Natural-number subtraction is guarded wherever it matters: `T - 1` in `core` (`k ≥ 1` forces `T ≥ 1`), `n - 2` in `edist_le_of_merge` (`2 ≤ n`), and `n - 2 * k + 1` in `four_le_ediam` (`hn`). `IsP` does not depend on the choice of integer lifts, by `IsP.rot` and `IsP.shift`.
- Duplicates, harmless: `R3.card_free` and `card_dbl` (`DrumIso.lean:513`) state the same count. `cycSucc_iter` (`Conn.lean:17`) repeats `iter_cycSucc_val` (`DrumIso.lean:551`). `R3.adj_of_forall` is a special case of `Mono.adj_of_disj`.
