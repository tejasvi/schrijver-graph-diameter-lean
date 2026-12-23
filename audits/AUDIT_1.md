# Audit 1: Lean check of the finite claims of "Diameters of Schrijver graphs" (audited when the note was titled
"The diameter of the 4-chromatic Schrijver graphs")

- **Auditor:** independent agent, read-only. This file is the only file I wrote outside my own scratch folder.
- **Date:** 2026-12-22, about 16:57Z.
- **Audited sources:** the Lean sources of this package before the changes listed in `AUDIT_1_RESPONSE.md`, 14 files. I re-hashed them at 16:56Z; the 12 Lean files are byte-identical
  to the ones the build used.
- **Note:** the note's `main.tex` (sha256 `d3f6eae1c7cc77708f9048df83df2e9d5d28167f89f37daa8f2e8ab3b5d7e1de`). Numbering is taken from `main.aux`:

  | Label | Number |
  |---|---|
  | eq:lptv | (1) |
  | eq:conj2 | (2) |
  | thm:main | Theorem 1.1 |
  | (remark) | Remark 3.1 |
  | cor:conj2 | Corollary 5.1 |
  | tab:diam | Table 1 |

- **Build evidence:** the compiler output of a clean build of the audited sources, complete (`ALLDONE 2026-12-22T16:38:55Z`).

## Verdict: SOUND WITH FIXES

**The statements are faithful.** The five statements (`stmt_C1`, `stmt_C1'`, `stmt_C2`, `stmt_C2'`, `stmt_small`) and the
definitions in `SGDiam/Spec.lean` say what the note claims:
- The vertex sets are shifted correctly from 1-based to 0-based.
- The range conditions are right: `k ≥ 3` for eq. (1), and `2 ≤ r ≤ k−2` for eq. (2).
- Mathlib's `diam`/`dist` are an acceptable rendering of diameter and distance (NOTE-1).
- `¬ PublishedTheorem6` and `¬ PublishedConjecture2` really refute the published statements, and the refutations come
  from genuine instances.

**The proofs are sound.** The proof chain is complete and every component of `diamCheck` is used. The only trusted
computation is the Lean kernel's own reduction. The build evidence is clean apart from MUST-1:
- all 12 files return rc=0;
- the axiom report lists only `propext`, `Classical.choice` and `Quot.sound` for all five theorems.

**What blocks release.** One build-criterion failure (MUST-1: three linter warnings in `SGDiam_Gen.out`; a one-line fix
followed by a rebuild) and two documentation issues (SHOULD-1, SHOULD-2).

**Not done.** The independent Python recomputation was skipped (§5).

## Findings

### MUST-1: warnings in the build log (fails the build criterion of no errors and no warnings; no effect on correctness or fidelity)

`SGDiam/Gen.lean:125`

    exact ⟨{0}, by simp, rfl, fun i hi hi1 => by simp at hi hi1 <;> omega, by simp⟩

`SGDiam_Gen.out` of that build (486 bytes) is the only non-empty `.out` file apart from the axiom report. It contains:

    SGDiam/Gen.lean:125:68: warning: Unused tactic linter: `<;>` should be replaced with `;` or be removed.
    SGDiam/Gen.lean:125:72: warning: Unused tactic linter: `omega` does nothing.
    SGDiam/Gen.lean:125:72: warning: this tactic is never executed

`simp at hi hi1` already closes the goal, since from `hi1 : i + 1 ∈ {0}` it gets `i + 1 = 0`. So `<;> omega` is dead
code, and the build criterion "rc=0 and no errors or warnings" fails for `SGDiam_Gen`.
**Fix:** write `fun i hi hi1 => by simp at hi hi1`. Then do a clean in-order rebuild of `SGDiam.Gen` and every module
downstream of it, and check that `SGDiam_Gen.out` is empty.

### SHOULD-1: the citation and numbering of "the published Theorem 6" is misattributed

`SGDiam/Spec.lean:7-9`. It also affects the docstrings at `Spec.lean:21, 24, 28` and the name `PublishedTheorem6`.

The module docstring places "the published Theorem 6 and Conjecture 2" in the journal version, "(Discrete Applied
Mathematics 350 (2024))". The note (`main.tex:49`) says instead:
- theorem and table numbers refer to arXiv:2112.01884v2;
- in the journal version, Theorem 6 is numbered **Theorem 5**;
- the authors could not consult the journal's full text, so they checked the conjectures only in arXiv v2.

A reader who looks up the journal will not find "Theorem 6".
**Fix:** use this wording: "They concern Theorem 6 and Conjecture 2 of A. V. Ledezma, A. Pastine, P. Torres and M.
Valencia-Pabon, *On the diameter of Schrijver graphs*, arXiv:2112.01884v2 (journal version: Discrete Appl. Math. 350
(2024) 15–30, where Theorem 6 is Theorem 5). The names `PublishedTheorem6` and `PublishedConjecture2` follow the arXiv
numbering." The Lean writes "Valencia-Pabón" and the note "Valencia-Pabon"; pick one.

### SHOULD-2: the vendored `SGCrit/Spec.lean` describes a different record, and nothing in this package says so

Lines: `SGCrit/Spec.lean:4-19`, read together with `SGDiam/Spec.lean:11-14` and `SGDiam.lean:3-7`.

The vendored file has to stay byte-identical. I checked that it is identical to
the copy in that release and to that release's `SHA256SUMS`.

Its module docstring titles the file "Edges at regular vertices of Schrijver graphs are critical: statements" and says
"The proofs are in `SGCrit.Main`". No such module exists in this package. The file also defines `stmt_colouring`,
`stmt_critical`, `premise_LS` and `SchrijverBound`, which this package never uses or proves. In a public release, a
reader can conclude that a file is missing, or that the SGCrit theorem belongs to this record.

**Fix** (leave the vendored file untouched): add a paragraph to the `SGDiam/Spec.lean` module docstring and to the root
module or README. It should say:
- `SGCrit/Spec.lean` and `SGCrit/Basic.lean` are verbatim copies from the SGCrit release; give their SHA-256 or the
  release name;
- only `cycSucc`, `CycIndep`, `SGVert` and `SG` (and the `cycSucc_val_*` lemmas of `Basic`) are used here;
- the other declarations in `SGCrit.Spec` are inert `Prop` definitions that are proved only in that release.

### NOTE-1: Mathlib's `diam` and `dist` are an acceptable rendering of "diameter" and "distance"

In the pinned Mathlib (56a00585):
- `SimpleGraph.diam G = G.ediam.toNat` (`Mathlib/Combinatorics/SimpleGraph/Diam.lean:265-266`);
- `dist u v = (edist u v).toNat` (`Metric.lean:206-207`);
- both take the junk value 0 on a disconnected graph or an unreachable pair.

This convention does no harm here:
1. **Every asserted value is positive.** `diam = d ≠ 0` gives `ediam ≠ ⊤` (`ediam_ne_top_of_diam_ne_zero`), so the
   graph is connected and `d` is its usual diameter. In the same way, `dist = 5` (or `8`) forces reachability.
2. **The negations really refute the published statements.** The published statements give finite values. If they
   held, every graph involved would be connected and Mathlib's `diam` would take the stated values. So each published
   statement implies its Lean rendering, and `¬ PublishedTheorem6` / `¬ PublishedConjecture2` imply that the published
   statements are false.
3. **The refutations come from genuine instances.** The proofs in `Main.lean` instantiate k = 6 (5 ≠ 4) and
   (k, r) = (10, 2), where 8 ≤ 6 + 1 fails. Both use diameters already proved positive.

**Suggestion:** add one sentence to `Spec.lean:13-14`: "Mathlib's `diam`/`dist` are 0 for disconnected graphs or
unreachable pairs; every value asserted here is positive, so it certifies connectivity and is the usual
diameter/distance."

### NOTE-2: `stmt_C1'` uses a vertex pair that the note does not contain

`u22` and `w22` (`Spec.lean:43-47`), and their distance 8 in `stmt_C1'`, do not appear in the note. The note gives only
the SG(14,6) pair and the drum-coordinate witnesses of Remark 3.1. The claim is kernel-checked, and the 1-based
docstrings match the 0-based sets. Either add the pair to the note (e.g. in Remark 3.1), or mark it in its docstring as
"a witness pair found by search, not listed in the note".

### NOTE-3: `stmt_C2'` does not state the inequality it violates

`stmt_C2'` (`Spec.lean:63-66`) is documented as "A second counterexample to the published Conjecture 2", but it asserts
only the values 9 and 7. The violation follows because 9 > 7 + 1. Optionally add the conjunct
`¬ ((SG 24 11).diam ≤ (SG 25 11).diam + 1)`, or start the docstring with "the values show that ...".

### NOTE-4: the evidence build bypasses the lakefile

- `lakefile.toml` and `lean-toolchain` were not part of the build input, which contains only the 12 Lean files.
- The build script runs `lean` directly. `LEAN_PATH` points to a prebuilt Mathlib copy, described in the script as
  Mathlib 56a00585 with v4.35.0.
- The flags are `-DautoImplicit=false -DrelaxedAutoImplicit=false --threads=1`, which match `[leanOptions]`.
- There is no `lake-manifest.json`.
- I could not check that Mathlib copy.

Before a public release, run one `lake build` from a clean checkout. Alternatively, ship `lake-manifest.json` and a
`BUILD_ORDER.txt`, as the SGCrit release does. The lakefile itself looks right: the `SGDiam` root pulls in every
`SGDiam.*` module, and `AxiomsCheck.+` selects `AxiomsCheck.SGDiamAxioms`.

### NOTE-5: names and docstrings in `Main.lean`

- The theorem docstrings `Main.lean:16, 23, 26, 33` are bare labels such as "(C1).".
- The labels C1, C1', C2 and C2' do not occur in the note.

Each docstring should state its claim and point to the note:

| Theorem | Place in the note |
|---|---|
| C1 | Introduction after Theorem 1.1; eq. (1); Remark 3.1 |
| C1' | Introduction ("one less when k ≡ 2 (mod 4)"); the paragraph after Corollary 5.1 |
| C2, C2' | Corollary 5.1 (first two examples); eq. (2) |
| small | Theorem 1.1 for k ≤ 12 |

Consider descriptive theorem names, e.g. `publishedTheorem6_false`, `publishedConjecture2_false`.

### NOTE-6: small code nits

- `Rot.lean:15-42`: `rotBy`, `rotBy_injective` and `cycSucc_rotBy` duplicate `SGCrit.rot`, `rot_injective` and
  `rot_cycSucc`, which are in the vendored `SGCrit/Basic.lean:67-81` with the same definition. Reuse them.
- `Gen.lean:50-51`: the name `LinIndep` suggests linear independence; `PathIndep` or `NoTwoConsec` would read better.
- `Small.lean`, `Big.lean`: add a comment saying where the certificates (`reps`, `s`, `l`) come from (e.g. an untrusted
  script) and that the kernel re-checks them. This is harmless as it stands.

### NOTE-7: packaging for release

The audited folder has no README, LICENSE, CITATION or VERIFICATION file; the SGCrit release has all of them. A release should
state the scope explicitly:
- Theorem 1.1 is checked only for 1 ≤ k ≤ 12;
- of Corollary 5.1, only the examples SG(22,10)/SG(23,10) and SG(24,11)/SG(25,11) are checked;
- the rest of Table 1 and of Corollary 5.1, including SG(27,12)/SG(28,12) and SG(39,18)/SG(40,18), is not checked.

### NOTE-8: the only `set_option`s are harmless

`set_option maxHeartbeats 1000000 in` appears at `Big.lean:11` and `Big.lean:17`, each scoped to one theorem. It only
raises the heartbeat budget, which is a resource limit, and cannot affect what is proved. The sources contain no other
`set_option`. The build adds `-DElab.async=false`, which is also harmless.

### NOTE-9: fidelity was checked against the note's account of LPTV

I compared the Lean statements with the note's transcription of LPTV: eqs. (1) and (2) and the surrounding text at
`main.tex:41-49`. I did not consult LPTV itself.

## What I verified, and how

### 1. Statement fidelity

I compared `SGDiam/Spec.lean` and the vendored definitions line by line with `main.tex`.

| Lean | Note | Result |
|---|---|---|
| `SG`, `SGVert`, `CycIndep`, `cycSucc` (`SGCrit/Spec.lean:24-39`) | definition at `main.tex:39` | Matches. Shifting `[n]` to `Fin n` by `i ↦ i-1` is an isomorphism of `C_n`, so distances and diameters do not change. The `U ≠ W` in `Adj` is redundant for k ≥ 1. |
| `publishedFormula k = 3 * k / 4 + k % 2` (`Spec.lean:22`) | right-hand side of eq. (1), `main.tex:43` | Matches: ℕ division is the floor, and `%` binds tighter than `+`. |
| `PublishedTheorem6` (`:25-26`): `∀ k, 3 ≤ k → diam SG(2k+2,k) = publishedFormula k` | eq. (1), "(k ≥ 3)" | Matches. |
| `PublishedConjecture2` (`:29-32`) | eq. (2): `D(2k+r) − D(2k+r+1) ∈ {0,1}` for `2 ≤ r ≤ k−2`, `main.tex:47` | Matches. For naturals, `x − y ∈ {0,1}` is the same as `y ≤ x ≤ y + 1`. Given `2 ≤ r`, `r ≤ k − 2` is the same as `r + 2 ≤ k`. No truncated subtraction occurs. |
| `noteFormula k = (3k+3)/4` (`:35`) | ⌈3k/4⌉ in Theorem 1.1 | Matches. |
| `u14 = {0,2,4,6,8,11}`, `w14 = {1,3,6,8,10,13}` (`:38,41`) | `{1,3,5,7,9,12}`, `{2,4,7,9,11,14}` at `main.tex:58` | Matches after shifting by −1. Every numeral is below n, so no `Fin` numeral wraps. `decide` proves the cardinality and the independence. |
| `u22`, `w22` (`:44,47`) | not in the note | The 1-based docstrings match the 0-based sets. See NOTE-2. |
| `stmt_C1` | `main.tex:58`: diameter of SG(14,6) is 5, LPTV's Table 1 lists 4, the pair is at distance 5 | Matches. |
| `stmt_C1'` | `main.tex:58` ("one less when k ≡ 2 (mod 4)"), `main.tex:216`, Table 1 (r = 2, k = 10: 8) | Matches. |
| `stmt_C2` | Corollary 5.1, first example; abstract | Matches. |
| `stmt_C2'` | Corollary 5.1, second example (k = 11, r = 2). `publishedFormula 11 = 9` agrees with Table 1. | Matches. |
| `stmt_small` | Theorem 1.1 restricted to 1 ≤ k ≤ 12 | Matches. |

The diameters proved in `Small.lean` for k = 1..12 are 1, 2, 3, 3, 4, 5, 6, 6, 7, 8, 9, 9. These equal ⌈3k/4⌉, and they
agree with Table 1 (r = 2, k = 6..12). SG(23,10) = 6 and SG(25,11) = 7 agree with Table 1 (r = 3). The orbit counts in
the `Big.lean` docstring are consistent:
- SG(23,10): |V| = C(13,10) + C(12,9) = 506. Since 23 is prime, every rotation orbit has size 23, giving 22 orbits.
- SG(25,11): |V| = C(14,11) + C(13,10) = 650. Since 5 does not divide 11, every rotation orbit has size 25, giving 26
  orbits.

The `reps` lists have exactly 22 and 26 entries.

### 2. Soundness chain

I read every proof file in full.

**Vertex list (`Gen.lean`).** Completeness is the theorem `mem_sgMasks`: every vertex's mask lies in `sgMasks`. Soundness
is `sgMasks_sound`: every entry decodes to a vertex with that mask. Both are proved theorems; nothing about them is
taken from computation.

**BFS (`BFS.lean`).** `reach_spec` says that bit `l` of `reach (adjLists L) s t` is set exactly when there is a walk of
length ≤ t. It assumes k ≥ 1 and `Nodup`. From it follow `edist_le_iff` and `edist_eq_of_pairCheck`.

**Rotations (`Rot.lean`).** `edist_rotV` holds because rotations are graph homomorphisms in both directions. The file
also proves `maskOf_rotV`.

**The check (`Check.lean`).** `diam_eq_of_check` uses all seven conjuncts of `diamCheck`:

| Conjunct | Where it is used |
|---|---|
| `incr L` | gives `Nodup`, used in `reach_spec` and `pairCheck` |
| `reps` indices `< length` | gives `hrlt`, so `getD 0` never falls back to its default |
| `coverAll` | rotates each vertex onto a representative |
| `reach … = 2^len − 1` | every vertex is within D+1 of each representative |
| `s < length`, `l < length`, `pairCheck` | a pair at distance exactly D+1 |

The upper bound uses `ediam_le_iff` and `edist_rotV`; the lower bound uses `edist_le_ediam`.

**The hypotheses cannot be met vacuously.** The only hypotheses are `1 ≤ k` and a closed Boolean that the kernel
evaluates. Completeness of the list is a theorem, so `coverAll` and `reps.all` cannot pass on an incomplete list.
`dist_eq_of_check` also uses `incr`, the two index equations (checked by the kernel) and `pairCheck`.

**Instances.** `Small.lean` and `Big.lean` prove 14 diameters and 2 distances. `Main.lean` proves:
- `C1`, by instantiating k = 6;
- `C2`, by instantiating (k, r) = (10, 2) and using the second conjunct;
- `C1'` and `C2'` directly;
- `small`, by `interval_cases` over k = 1, …, 12.

**Forbidden constructs.** A grep of all 12 Lean files for `sorry`, `admit`, `axiom`, `native`, `implemented_by`,
`extern`, `unsafe`, `opaque`, `instance`, `attribute`, `macro`, `elab`, `partial`, `noncomputable`, `debug` and
`skipKernel` found nothing. The only `set_option` is `maxHeartbeats` (twice, NOTE-8). No declaration shadows `SG`, `diam`
or `stmt_*`.

**Trusted computation.** Only the kernel's own reduction is trusted. The certificate checks use `decide +kernel`. Plain
`decide` appears only on tiny goals (`1 ≤ k`, the explicit vertices, formula arithmetic, final contradictions); the
elaborator evaluates these and the kernel then re-checks them. No `Lean.ofReduceBool` appears in the axiom report.

### 3. Axioms and build (complete)

- **Axioms.** `AxiomsCheck_SGDiamAxioms.out` reports `[propext, Classical.choice, Quot.sound]` for each of `SGDiam.C1`,
  `C1'`, `C2`, `C2'` and `small`, and nothing else.
- **Results.** `RESULTS.txt` shows START at 16:35:04Z and ALLDONE at 16:38:55Z. All 12 modules returned rc=0 and were
  built in dependency order into a fresh output folder.
- **Timing.** Every `.time` file shows exit status 0. The largest job was `SGDiam.Big`: 2:50 wall time and 8.96 GB max RSS.
- **Logs.** Every `.out` file is empty except `SGDiam_Gen.out` (MUST-1) and the axiom report.

### 4. Byte identity (Python `hashlib`; `sort` not used)

- The build input and the audited sources are identical for all 12 of 12 Lean files. `lakefile.toml` and
  `lean-toolchain` exist only in the audited sources; they were not part of the build input (NOTE-4).
- The checksum list of the build input matches for 12 of 12 entries.
- The hashes recorded in `RESULTS.txt` match the audited sources for 12 of 12 files.
- The vendored `SGCrit/Spec.lean` and `SGCrit/Basic.lean` match the SGCrit release and its `SHA256SUMS`.
- At 16:56Z I re-hashed the audited sources with `sha256sum`; nothing had changed.
- `lean-toolchain` says v4.35.0, and the lakefile pins Mathlib to `56a00585…`. The build used the v4.35.0 toolchain.

### 5. Independent recomputation: skipped

The machine on which I was allowed to run programs stayed above its load limit throughout the audit, so I did not run
my recomputation. The script is my own code. It enumerates all k-subsets by
brute force with a cyclic-independence filter, and checks the count against C(n−k,k) + C(n−k−1,k−1). It then runs a
plain BFS from every vertex, with no symmetry reduction. It checks:
- connectivity and the 14 diameters: k = 1..12, SG(23,10) and SG(25,11);
- the distances of the SG(14,6) pair and the u22/w22 pair;
- the rotation-orbit counts.

**Because it was not run, this audit has no independent numerical confirmation.** The values rest on
the kernel-checked certificates and on the consistency checks in §1.

### 6. Process notes

- I did not build, run or `lake` any Lean. I downloaded nothing and used no web or external service.
- The byte-identity checks in §4 used short Python `hashlib` runs, under a second each on 14 small files.
- My scratch files (progress notes, drafts and scripts; a few KB) are not part of this package.
