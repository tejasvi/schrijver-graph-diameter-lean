# Audit: the drum isomorphism (modules `IsoSpec` and `DrumIso`), the chain to Theorem 1.1, the changed docstrings and the README draft of the Lean check of "Diameters of Schrijver graphs"

Date: 2026-12-23

## Scope and method

This is an independent, read-only review. I did not write the code. No Lean, `lake`, Python or other build tool or script was run. Files were read with `cat`, `sed`, `grep`, `head`, `tail`, `wc`, `ls`, `find` and `awk`, compared with `cmp` and `diff`, and hashed with `sha256sum`. Nothing was sent to any external service. Paths are relative to the root of the Lean project.

Files read in full:

| File | sha256 |
|---|---|
| note, final version (`main.tex`) | `1c37c8488e3495e6185ae22bed487a26267ac43f2f4a3675727e12b96cbb50fa` |
| `SGDiam/IsoSpec.lean` (new) | `e164501662d0cd978075347ebd70cbf400127c9814d05b7200e52a65c0c1729b` |
| `SGDiam/DrumIso.lean` (new) | `a97843380d202dd5cfc9f6b3c49e93fd5d84f743abc0a242e747d4eba8d77cca` |
| `SGDiam/DrumSpec.lean` | `64b4f78584aefd487c6d268c8116cc19fc0f5cf0ff15ebd978aa33c0f44b09b9` |
| `SGDiam/DrumDist.lean` | `afde08cd5bd59be92cd27b55c23d8b103590a5f386af57877cdee80227b56448` |
| `SGDiam/Thm11.lean` | `fff85a08254d23175ad8da86ba1cb74138cf9323cb0877631db2dd3fce726a58` |
| `SGDiam/Spec.lean` | `4b0bf4908dfd1a76ae68cd22f9428a444730fff6154d90d459141b17bbc1dd35` |
| `SGDiam/Main.lean` | `d06095a7ba1cbe98fa3b54c06521b3b3b87368a6111c766132b18bc4e6752205` |
| `SGDiam/Big.lean` | `e90f7de655d1e991398734a383d40d0287ee2ab5e2609251362151f0b29569e7` |
| `SGCrit/Spec.lean` | `8afebd3c340c5df6f4e3bda7fb66440d2914005bc6c6111280345d5d9b5c821a` |
| `SGCrit/Basic.lean` | `c0faea480b33914ae61a5728de6aa7ae08c1c1c90e0151880a8f8a9ea9b1e645` |
| `SGDiam.lean` (root) | `71a36339cdea32220114cae9ed7b21cdb10a34d01dfb9687f2c8bf76b222b376` |
| `AxiomsCheck/SGDiamAxioms.lean` | `51be72f5f1280a8f017ea550f3a7bfd06b2094e7ab4750c7faa894a18eb8e97f` |
| `lakefile.toml` | `ef00d69e478dd372e62fcb843db7dec6104714fb9801d8ff4e99bac369280815` |
| `lean-toolchain` (`leanprover/lean4:v4.35.0`) | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` |
| README draft | `9008fb92fc577bbf906bd716552905577e89449f45bf5308a101a6b3c9ad2b8b` |

`SGDiam/Gen.lean`, `BFS.lean`, `Rot.lean`, `Check.lean` and `Small.lean` (finite claims, audited earlier) were only grepped and hashed. For context I also read the earlier audit of `DrumSpec`, `DrumDist` and `Thm11` with its response, and the earlier, unpublished release folder of this package (its README, `CITATION.cff`, `BUILD_ORDER.txt`, `VERIFICATION.md` and Lean sources).

Build evidence read: the recorded clean build of all 17 modules, consisting of its manifest (sha256 of every compiled source, start and end times, exit codes), the compiler output of every module, the timing files and the axiom-check output.

## Verdict

**SOUND WITH FIXES.** There are no MUST findings.

- `stmt_st` is exactly Theorem 2.1 of the note for every `k ≥ 1`, and `stmt_thm11_all` is exactly Theorem 1.1 for every `k ≥ 1`. The statement of `stmt_thm11_all` mentions neither the drum nor `STDrumIso`, so its meaning depends only on `SG`, Mathlib's `diam` and `noteFormula`.
- `drumIso` is a genuine graph isomorphism `reducedDrum (k+1) ≃g SG (2k+2) k` for `k ≥ 1`, and `st` is its inverse wrapped in `Nonempty`. Every lemma about `stab` states what the module docstring says. Three hypotheses are redundant (N7); none is trivializing.
- There is no `sorry`, `admit`, axiom declaration, `native_decide`, `unsafe`, `implemented_by`, `extern` or `opaque` anywhere in the chain. `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for `st`, `thm11_all` and the ten older theorems. The single `set_option maxHeartbeats` in the new code is harmless.
- The manifest of the clean build lists, for each of the 17 Lean files, the sha256 I computed. So no file was edited after the build. Compared with the earlier, unpublished release folder, `Spec`, `DrumSpec` and `Thm11` changed only in docstrings.
- The README is accurate in its results, its named-input paragraph and its release wording. Three passages need correction (S1–S3). The changed docstrings are accurate, apart from minor points (N1–N3, N8).

## Findings

### MUST

None.

### SHOULD

**S1. README:102–104. The description of `nbr_class` is wrong for layer 0 and drops its hypothesis.**
The README says that an independent `k`-set disjoint from `stab k u` "is the complement of `stab k u` minus two points, one from each pair of consecutive points of that complement, and it is the set of a neighbour of `u` (`nbr_class`)".
- In layer 0, the complement of `stab k u` has the offsets `{1} ∪ {0, 2, 4, …, 2k}`. Its two pairs of consecutive points, `{0,1}` and `{1,2}`, overlap.
- The sets of the neighbours along the long edges of layer 0 are the complement minus `{1, d}`, for any even offset `d`. For `d ≥ 4` the point `d` lies in no pair, so "one from each pair" is false exactly for these neighbours.
- `nbr_class` (DrumIso.lean:320–322) assumes that the layer of `u` is less than `k`. Layer `k` is handled in `Phi_adj` (DrumIso.lean:710–719) through `γ(u)`, which lies in layer 0.

The module docstring (DrumIso.lean:15–17) is correct: "it contains at most one point of each pair of consecutive points of that complement".
Suggested replacement for README:102–104:
> - Adjacent drum vertices have disjoint sets (`disj_of_adj`). Conversely, an independent `k`-set disjoint from
>   `stab k u` is the complement of `stab k u` minus two points, and it contains at most one point of each pair of
>   consecutive points of that complement. If the layer of `u` is less than `k`, it is the set of a neighbour of `u`
>   (`nbr_class`); for `u` in layer `k`, `Phi_adj` applies this to `γ(u)`, which lies in layer `0` and has the same set.

**S2. README:130–133. One "Not formalized" item still covers values that are now proved.**
The item lists "the values in Table 1 and Corollary 5.1 not listed above".
- Row `r = 2` of Table 1 gives `D(SG(2k+2,k))` for `6 ≤ k ≤ 22`. I checked all 17 entries against `⌈3k/4⌉`, and they agree. So `thm11_all` proves the whole row.
- In the previous README, the entries for `13 ≤ k ≤ 22` rested on the named input. Now they have none.
- The parenthesis, which names `(27,12)`, `(28,12)`, `(39,18)` and `(40,18)`, is still correct: those are values for `r = 3` and `r = 4`.

Suggested replacement for README:130–133:
> - Conjecture 5.2, and the computations of Section 5 other than those above: the values in Table 1 for `r ≥ 3` and
>   in Corollary 5.1 not listed above (in particular the examples `(27,12)`, `(28,12)` and `(39,18)`, `(40,18)` of
>   Corollary 5.1), the check of the formula of Conjecture 5.2 for `31 ≤ k ≤ 45`, the value `D(SG(54,25)) = 12`, and the
>   consistency of Table 1 with Conjecture 1 of Ledezma et al. (The row `r = 2` of Table 1 lists `⌈3k/4⌉` for
>   `6 ≤ k ≤ 22` and is covered by `thm11_all`.)

**S3. README:141–142. The list of declarations used from the reproduced `SGCrit` files is now incomplete.**
The README says "This package uses only `SG`, `SGVert`, `CycIndep`, `cycSucc`, the rotations `rot`, `rotSet` and lemmas about them". `DrumIso.card_dbl` (DrumIso.lean:515–525) uses the definition `cycPred` of `SGCrit/Basic.lean`, with `cycSucc_cycPred` and `cycPred_cycSucc`. No other module uses `cycPred`, so this is new in this round. The same sentence is in `SGDiam/Spec.lean` (N2).
Suggested replacement for the sentence:
> This package uses only `SG`, `SGVert`, `CycIndep`, `cycSucc`, its inverse `cycPred`, the rotations `rot`, `rotSet`
> and lemmas about them.

### NOTE

Changes to `.lean` docstrings (N1–N3, N7, N8) should be made only together with a new clean build and axiom check; see N13.

**N1. IsoSpec.lean:6–7.** The docstring still calls `STDrumIso k` "the named input `STDrumIso k` of `SGDiam.DrumSpec`". The README defines a named input as "a result not formalized here" (README:30), and `STDrumIso k` is now proved (`st`). The README, the new `DrumSpec` docstring and `Spec.lean` all avoid the term for it. Suggested replacement for IsoSpec.lean:6–8:
> `stmt_st`: Theorem 2.1 of the note (Simonyi and Tardos, Theorem 4 in the numbering of arXiv:1912.03724v1), that is,
> `STDrumIso k` of `SGDiam.DrumSpec` for every `k ≥ 1`. `stmt_thm11_all`: Theorem 1.1 of the note for every `k ≥ 1`,
> with no named input. Both are proved in `SGDiam.DrumIso`.

**N2. Spec.lean:21–22.** This is the Lean twin of S3: "Only `SG`, `SGVert`, `CycIndep`, `cycSucc`, the rotations `rot`, `rotSet` and lemmas about them are used here". Suggested: "Only `SG`, `SGVert`, `CycIndep`, `cycSucc`, its inverse `cycPred`, the rotations `rot`, `rotSet` and lemmas about them are used here;".

**N3. Spec.lean:25–29 (closing paragraph).**
- Its first sentence is accurate.
- "the computations of Section 5 other than those stated here" can be read as including row `r = 2` of Table 1. That row is not stated in this file, but it follows from `thm11_all` (S2).
- Line 27 is 167 characters long; every other line of the Lean sources is at most 120.

Suggested replacement for Spec.lean:26–29:
> with no named input; Theorem 2.1 of the note, the drum isomorphism of Simonyi and Tardos, is `SGDiam.st`. Not
> formalized: the properties of `γ` stated in Section 2 other than `γ ∘ γ = id`; the identity
> `D(SG(2k+1,k)) - D(SG(2k+2,k)) = ⌊k/4⌋` of Section 1; Remark 3.1; Section 4 (Proposition 4.1, Lemmas 4.2–4.6,
> Proposition 4.7, Theorem 4.8); Conjecture 5.2; and the computations of Section 5 other than those stated in this
> package (the row `r = 2` of Table 1 follows from `SGDiam.thm11_all`).

**N4. README:121–133 and Spec.lean:26–29. One claim of the note is neither formalized nor listed.**
The abstract and Section 1 (main.tex:58) compare (1) with Theorem 1.1 for general `k`: the two values agree when `k` is odd or divisible by 4, and (1) is one less when `k ≡ 2 (mod 4)`. Only the instances `k = 6`, `10` and `11` are checked (`C1`, `C1'`, `C2'`). I verified the arithmetic by hand for `k mod 4 = 0, 1, 2, 3`. Suggested extra bullet after README:126:
> - The comparison of (1) with Theorem 1.1 for general `k` (Section 1 and the abstract): the two values agree when `k`
>   is odd or divisible by 4, and (1) is one less when `k ≡ 2 (mod 4)`. Only `k = 6`, `10` and `11` are checked here
>   (`C1`, `C1'`, `C2'`); with `thm11_all` the general statement is elementary arithmetic, but it is not stated.

Optionally, README:126 could add: "With `thm11_all`, the missing ingredient is `D(SG(2k+1,k)) = k`."

**N5. README:1 (title) and `CITATION.cff`.**
- The title says "Theorem 1.1 for every k". The theorem is stated for `k ≥ 1`, and the earlier audit asked for `k ≥ 1` in a heading for the same reason.
- The title also leaves out Theorem 2.1, which is the main addition of this round.
- Suggested title:

  > # SGDiam — Lean 4 check of "Diameters of Schrijver graphs" (Theorems 1.1 and 2.1 for every k ≥ 1 and the finite claims, with no named input)

- The `CITATION.cff` of the earlier, unpublished release folder copies the old title, "(Theorem 1.1 from one named input; finite claims with no named input)". It must be updated together with the README.

**N6. README:146–153 (Building) and the release files.**
Values for the placeholders, taken from the recorded build:
- `__TEXSHA__`: `1c37c8488e3495e6185ae22bed487a26267ac43f2f4a3675727e12b96cbb50fa`, the same note as in the earlier audit.
- Under the convention of the previous response, `__KERNELTIME__` is the sum of the wall-clock times of `Small` (11.5 s) and `Big` (99.5 s), that is, 111 s or "about 2 minutes".
- Under the same convention, `__PEAKMEM__` is 8,905,608 KiB for `Big`, about 9.1 GB (8.5 GiB). This is also the peak of the whole build; `DrumIso` peaks at 7,349,636 KiB, about 7.5 GB.

Points on the wording and on the release files:
- The new `DrumIso` is now the slowest module: 128.7 s of elaboration, mostly `omega`. `DrumDist` takes 48.1 s. The per-file wall-clock times add up to about 313 s. The README mentions only the kernel checks. Suggested addition: "Elaborating `DrumIso` takes about 2 minutes and `DrumDist` about 1 minute (mostly `omega`); the per-file compile times add up to about 5 minutes."
- "most of it for `SG(23,10)` and `SG(25,11)`" cannot be checked from per-file timings. What the timings do show is that `Big` takes 99.5 of the 111 s. Optional rewording: "most of it for the five graphs `SG(2k+3,k)`, `7 ≤ k ≤ 11` (204 to 650 vertices)".
- `lean/BUILD_ORDER.txt` of the earlier, unpublished release folder has no entries for the new modules. Add `SGDiam/IsoSpec.lean` to wave 4, since it imports only `DrumSpec`. Add `SGDiam/DrumIso.lean` to wave 6, since it imports `Thm11`, `IsoSpec` and `SGCrit.Basic`. The recorded build ran in an order consistent with these waves.
- `VERIFICATION.md` must change from 15 files, 14 library modules and 10 axiom lines to 17 files, 16 library modules and 12 axiom lines.
- As in the earlier, unpublished release folder, `build_final/` should hold only the compiler outputs. The run manifest names the build host, and the timing files contain absolute paths.

**N7. Redundant hypotheses and one docstring in `DrumIso` (harmless).**
- `nbr_class` (DrumIso.lean:320): `hk : 1 ≤ k` follows from `hu : u.1.val < k`.
- `dbl_parity` (DrumIso.lean:588): `hn2 : n % 2 = 0` is not needed.
  - Along the forward arc from `α` to `β`, membership alternates, starting with `α + 1 ∉ S`, and `β ∉ S`. So the length of the arc is odd for every `n`. This is also how the proof proceeds; its final `omega` step does not need `hn2`.
  - Moreover, by `card_dbl`, exactly two double points force `n = 2|S| + 2` to be even.
  - The docstring's "(for even `n`)" is therefore only a harmless restriction.
- `eq_of_dbl` docstring (DrumIso.lean:556): "An independent set is determined by its double points" omits the hypothesis `hα` that there is at least one double point. Without it the claim is false: for `n = 2k` the two alternating sets have no double points. Suggested: "Two independent sets with the same double points, at least one of which exists, are equal."

None of these is trivializing. In the chain, each statement is applied with satisfiable hypotheses: `nbr_class` to a vertex of layer less than `k`, `dbl_parity` to the two double points produced by `card_dbl`, and `eq_of_dbl` with `α` a double point.

**N8. Headers and small wording points (only with a rebuild).**
- DrumSpec.lean:4, Thm11.lean:4, IsoSpec.lean:4 and SGDiam.lean:8–9 say "for every `k`", but the statements require `k ≥ 1`.
- SGDiam.lean:8–9 reads "in `SGDiam.Spec` (…) and `SGDiam.DrumSpec` (…) and `SGDiam.IsoSpec` (…)". Use "`A`, `B` and `C`".
- The junk-value remark at DrumSpec.lean:23–25 covers `stmt_reducedDiam` and `stmt_thm11`, but not `stmt_thm11_all`, which is in `IsoSpec`. The same reasoning applies, since `noteFormula k ≥ 1` for `k ≥ 1`. One sentence in `IsoSpec` would close the gap.
- The `DrumIso` module docstring could mention that `Phi_adj` handles layer `k` through `γ`.

**N9. README:157–160 (Review).** This audit also covered the docstrings that changed in `DrumSpec`, `Thm11`, `Spec` and `SGDiam.lean`. Suggested: "… and the modules `IsoSpec` and `DrumIso`, the docstrings changed with them, and this README in `audits/AUDIT_3.md` (response `audits/AUDIT_3_RESPONSE.md`)."

**N10. Release rules are met.**
- A grep over the README draft and over the docstrings of the new and changed modules finds none of the excluded phrases.
- The term used is always "named input" or "with no named input".
- README:30 defines a named input as "a result not formalized here, taken as an explicit hypothesis". The earlier audit accepted this singular wording.
- The README contains no internal project codes, machine names or local paths.
- It does not claim that `lake build` was run. README:148–150 says that the recorded build did not use `lake`, and README:152–153 offers the `lake` commands only for convenience.
- The identifier `premise_LS` occurs only in the reproduced, unchanged `SGCrit/Spec.lean`, which is not README text.

**N11. `set_option`, `instance` and `noncomputable` in `DrumIso` (harmless).**
- `set_option maxHeartbeats 4000000 in` (DrumIso.lean:317) applies to `nbr_class` only. It raises an elaborator resource limit and does not affect what the kernel checks. The five `maxHeartbeats 1000000` uses in `Big.lean` were audited earlier.
- `instance (i e : ℕ) : Decidable (pat i e)` (DrumIso.lean:62) is built by `unfold pat; infer_instance`, an ordinary decision procedure for a new predicate.
- `drumIso` is `noncomputable` only because `Equiv.ofBijective` uses choice. The axiom report already accounts for `Classical.choice`.

**N12. The proofs inherit no named input from the context modules.** `thm11_all` uses `thm11` with `st k hk`. `thm11` uses `diam_eq_of_iso` and `reducedDiam`, which rests on `reducedDrum_edist`, `qpot_le` and `exists_far`. The code of these is unchanged since the earlier audit (see N13).

**N13. Build evidence and changes since the earlier, unpublished release folder.**
- The manifest's 17 hashes equal the hashes of the files read. All 17 exit codes are 0.
- Every compiler-output file is empty except the axiom check, whose 12 lines all report `[propext, Classical.choice, Quot.sound]`.
- Each file was compiled directly with `lean` v4.35.0, with `autoImplicit` off, in an order consistent with the imports.
- Comparison with the Lean sources of the earlier, unpublished release folder:
  - Byte-identical: `SGCrit/Spec`, `SGCrit/Basic`, `Gen`, `BFS`, `DrumDist`, `Rot`, `Check`, `Small`, `Big`, `Main`, `lakefile.toml` and `lean-toolchain`.
  - `Spec`, `DrumSpec` and `Thm11` differ only in docstrings.
  - `SGDiam.lean` adds `import SGDiam.DrumIso` and a docstring change.
  - The axiom check adds that import and the two lines for `st` and `thm11_all`.
- Any further edit to a `.lean` file, including the docstring NOTEs above, needs a new clean build and axiom check, and the README's build claims and `VERIFICATION.md` must then refer to that build.

## Details

### Q1. Are `stmt_st` and `stmt_thm11_all` faithful? (IsoSpec.lean:16–21)

**`stmt_thm11_all`** is `∀ k, 1 ≤ k → (SG (2*k+2) k).diam = noteFormula k`.
- `noteFormula k = (3k+3)/4` (Spec.lean:52), which is `⌈3k/4⌉` on the naturals.
- In `SG n k` (SGCrit/Spec.lean:24–39), the vertices are the `k`-subsets of `Fin n` containing no `i` together with `(i+1) mod n`. Two vertices are adjacent when they are distinct and disjoint; for `k ≥ 1`, disjointness already implies distinctness. This is the note's `SG(n,k)`, shifted down by one.
- Mathlib's `diam` is `ediam.toNat`. For `k ≥ 1` we have `noteFormula k ≥ 1`, so the equation forces a finite `ediam` on a nonempty graph. Hence the graph is connected, and the value is the usual diameter.
- The range `k ≥ 1` is the note's.
- No other declaration named `SG` or `noteFormula` exists, and no notation or macro is defined, so the names resolve to the definitions above.

**`stmt_st`** is `∀ k, 1 ≤ k → STDrumIso k`, where `STDrumIso k := Nonempty (SG (2*k+2) k ≃g reducedDrum (k+1))` (DrumSpec.lean:124–125). This is Theorem 2.1 as stated in the note. I re-checked the drum encoding that the earlier audit verified:
- `drumRel` gives the edges of `P_h □ C_{2h}` and the odd-difference pairs in layers `0` and `h − 1`.
- `drumGam` is `(i,j) ↦ (h−1−i, j+h)`.
- `reducedDrum` is the quotient by `{u, γ(u)}`, with `fromRel`.
- For `h ≥ 2`, `u` and `γ(u)` are never adjacent. A layer edge needs `i = h−1−i`, which is an interior layer, and the columns differ by `h ≢ ±1 (mod 2h)`. A vertical edge needs equal columns. So the distinctness condition of `fromRel` removes nothing.

### Q2. The map `stab` and the isomorphism (DrumIso.lean)

Write `n = 2k+2` and `h = k+1`. Let `u = (i, j)` be a drum vertex with layer `0 ≤ i ≤ k`. The offset of `x` is `e = (x − j + i) mod n`; `offs` computes `(x + n + i − j) % n`, with no truncated subtraction since `j < n`. So `stab k u` is the set of points whose offsets lie in `P_i = {2, 4, …, 2i} ∪ {2i+3, 2i+5, …, 2k+1}`.

| Lemma (line) | Statement | Docstring claim | Assessment |
|---|---|---|---|
| `card_stab` (127) | `(stab k u).card = k` | independent `k`-set | Correct. `\|P_i\| = i + (k − i)`. |
| `indep_stab` (165) | `CycIndep (stab k u)` | same | Correct. The cyclic gaps of `P_i` are 2 inside each block, 3 at the two junctions, and 4 when `i = 0` or `i = k`; never 1. |
| `stab_gam` (176) | `stab k (γ u) = stab k u` | same | Correct. `γ(i,j) = (k−i, j+k+1)` shifts offsets by `−(2i+1)`, and `P_{k−i} + (2i+1) ≡ P_i (mod n)`: each block maps onto the other. |
| `dbl_stab` (190) | `x, x+1 ∉ stab k u ↔ offset ∈ {0, 2i+1}` | the two double points | Correct. Every other offset `e` has `e` or `e+1` in `P_i`. |
| `stab_inj` (267) | `stab k u = stab k v → v = u ∨ v = γ u` | injective on classes | Correct. The double points are `j − i` and `j + i + 1`, at forward distance `2i+1`. Swapping them gives forward distance `2(k−i)+1`, which is the vertex `γ(u)`. |
| `disj_of_adj` (305) | `Adj u v → Disjoint (stab k u) (stab k v)` | same | Correct. A horizontal step gives `P_i + 1`, disjoint from `P_i`. A vertical step gives `P_{i+1} − 1 = {1, …, 2i+1} ∪ {2i+4, …, 2k}`. On a long edge, `P_0` consists only of odd offsets and `P_k` only of even ones, and an odd shift flips parity. |
| `nbr_class` (320) | `1 ≤ k`, layer `< k`, `S` independent, `\|S\| = k`, disjoint from `stab k u` → `∃ w, Adj u w ∧ stab k w = S` | same | Correct; `hk` is redundant (N7). |
| `card_dbl` (512) | `#double points + 2\|S\| = n` for independent `S` | `n − 2\|S\|` double points | Correct. `Fin n` splits into the double points, `S` and the predecessors of `S`. |
| `eq_of_dbl` (557) | same double points, plus one double point `α` → `S = U` | "determined by its double points" | The statement is correct; the docstring omits `hα` (N7). |
| `dbl_parity` (588) | exactly two double points → odd forward distance | same, "for even `n`" | Correct; `hn2` is redundant (N7). |
| `stab_surj` (638) | every independent `k`-set is some `stab k u` | same | Correct. With forward distance `2i+1` from `α` to `β`, take `u = (i, α + i)`. |
| `Phi_adj` (702) | `SG.Adj (Phi p) (Phi q) ↔ reducedDrum.Adj p q`, for `1 ≤ k` | (not in the docstring) | Correct. |

**The converse direction (`nbr_class`).** The complement of `P_i` is `T = {0} ∪ {1, 3, …, 2i+1} ∪ {2i+2, 2i+4, …, 2k}`, with `k+2` elements.
- For `0 < i < k`, the consecutive pairs in `T` are `{0,1}` and `{2i+1, 2i+2}`. Removing one point from each gives four sets. These are the sets of `(i, j−1)`, `(i, j+1)`, `(i+1, j)` and `(i−1, j)`, which are the four cases of the proof (offset shifts `1`, `n−1`, `1`, `n−1`).
- For `i = 0`, `T` is `{1}` together with all even offsets. The `k+2` admissible sets are:
  - `T∖{1, d}` for even `d`, which is the set of `(0, j + d − 1)`, a long-edge or horizontal neighbour;
  - `T∖{0, 2}`, which is the set of `(1, j)`.
- These counts, 4 and `k+2`, equal the degrees of interior and end-layer classes of `D'_{k+1}` computed in the earlier audit.
- In `Phi_adj`, a vertex of layer `k` is replaced by `γ(u)`, which lies in layer 0 and has the same set (`stab_gam`) and the same class. `nbr_class` then gives `w`, and `Phi_injective` identifies the class of `w` with the class of `v`.
- The reverse implication uses `disj_of_adj` for either orientation of the `fromRel` relation. Distinctness follows from `Phi_injective`.

**Small cases, by hand.**
- `k = 1`: `stab(0,j) = {j−1}` and `stab(1,j) = {j+1}`. So `Phi` maps the four classes bijectively onto the singletons of `SG(4,1) = K₄`.
- `k = 2`: `stab(1,j) = {j+1, j+4}`, of type `{a, a+3}`. `stab(0,j) = {j+3, j+5}` and `stab(2,j) = {j, j+2}`, of type `{a, a+2}`. This matches the explicit isomorphism given in the earlier audit.

**Assembly.**
- `Phi` is `Quotient.lift` of `u ↦ ⟨stab k u, card_stab, indep_stab⟩`, and it respects the setoid by `stab_gam`.
- `drumIso k hk` has `toEquiv := Equiv.ofBijective (Phi k) ⟨Phi_injective k, Phi_surjective k⟩` and `map_rel_iff' := Phi_adj hk`. With Mathlib's `RelIso` convention this reads `SG.Adj (Phi p) (Phi q) ↔ reducedDrum.Adj p q`, so the orientation is right.
- `st := fun k hk => ⟨(drumIso k hk).symm⟩` has type `stmt_st`, and `thm11_all := fun k hk => thm11 k hk (st k hk)` has type `stmt_thm11_all`.

**Escapes.**
- Grep over all 17 files finds:
  - no `sorry`, `admit`, `axiom` declaration, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`, `macro`, `notation` or `attribute`;
  - in `DrumIso`, only the items of N11;
  - in `Big`, the five audited `maxHeartbeats` lines.
- The axiom report rules out `sorryAx` and `Lean.ofReduceBool`.

### Q3. README draft

- **Title and first paragraph (README:1–6).** The first paragraph is accurate: Theorem 1.1 for every `k ≥ 1` with no named input, including Theorem 2.1; the failure of (1) at `k = 6` and `k = 10`; the first two examples of Corollary 5.1; the first values for `r = 3`; and the separate computation for `1 ≤ k ≤ 12`. For the title, see N5.
- **"No theorem of this package has a named input" (README:30–34).** This is true. The only theorem with a hypothesis, `thm11`, takes `STDrumIso k`, which `st` proves. The paragraph states exactly this. The vendored `premise_LS`, `SchrijverBound` and `stmt_critical` are definitions, not theorems, and README:140–143 says that they are not used.
- **Results (README:36–67).** Every theorem name, statement name and paraphrase matches the Lean. The new entries are `thm11` "from Theorem 2.1", `st` and `thm11_all`. "These twelve theorems" matches the 12 lines of the axiom check.
- **The drum model (README:69–90).** This section is unchanged and was audited earlier. It is still accurate.
- **The isomorphism (README:92–107).**
  - The definition of `stab` is correct.
  - So is the gloss "points of one parity on one arc and of the other parity on the complementary arc". Take the arcs of offsets `{1, …, 2i+1}` and `{2i+2, …, 2k+1, 0}`: the first contains exactly the even offsets of `P_i` and the second exactly the odd ones, and since `n` is even, the parity of an offset determines the parity of `x`.
  - The injectivity and surjectivity bullets are correct.
  - The adjacency bullet needs S1.
- **Not formalized (README:121–133).**
  - The `γ` item is still accurate: `stab_gam` and `drumDist_gam_gam` mention `γ`, but no theorem states that `γ` is an automorphism, that it has no fixed points, or that `u` and `γ(u)` are non-adjacent.
  - The identity item and the Remark 3.1 item are accurate. The Remark item now correctly says that Theorem 1.1 is proved for all `k ≥ 1`.
  - The Section 4 item is accurate.
  - The Section 5 item needs S2.
  - One claim is missing (N4).
  - No item still describes Theorem 2.1 as not formalized.
- **Contents (README:135–144).** The module lists match the 13 files in `SGDiam/` and the other files of the package. The `SGCrit` sentence needs S3.
- **Building (README:146–153).** This section is accurate for the recorded build: direct `lean`, no `lake`, no errors or warnings. For the placeholders and the new module times, see N6.
- **Review and Acknowledgement (README:155–166).** Both are consistent with the audit history; see N9. Neither names any model or company.

### Q4. Docstrings changed in this round

- **DrumSpec.lean:3–25 (module docstring).** Accurate. `STDrumIso k` is described as a `Prop`-valued definition that `thm11` uses and `st` proves; `thm11_all` is said to have no named input. The encoding paragraph is the corrected text from the earlier audit (see N8 for one gap).
- **DrumSpec.lean:122–123 (`STDrumIso`).** Accurate.
- **DrumSpec.lean:127–128 (`stmt_thm11`).** Accurate.
- **Thm11.lean:3–13 and :137–138.** Accurate. The `thm11` docstring now points to `SGDiam.DrumIso`.
- **Spec.lean:25–29 (closing paragraph).** The first sentence is accurate. For the "Not formalized" sentence, see N3 and N4; for the stale sentence just above it, at :21–22, see N2.
- **SGDiam.lean:5–12.** Accurate as to which module holds which result. For the wording, see N8.
- **New modules.** The `IsoSpec` docstrings are accurate except for N1. The `DrumIso` module docstring matches the lemma statements (Q2), with `eq_of_dbl` (N7) as the only imprecision.
