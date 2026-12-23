# Audit: Theorem 1.1 of "Diameters of Schrijver graphs" from the drum model (modules `DrumSpec`, `DrumDist`, `Thm11`) and the release README draft

Date: 2026-12-22

## Scope and method

This is an independent, read-only review. I did not write the code. No Lean, lake, Python or other build tool or script was run. Files were read with `cat`, `sed`, `grep`, `head`, `tail`, `wc` and `ls`, and hashed with `sha256sum`. Nothing was sent to any external service. Paths are relative to the root of the Lean project.

Files read in full:

| File | sha256 |
|---|---|
| note, final version (`main.tex`) | `1c37c8488e3495e6185ae22bed487a26267ac43f2f4a3675727e12b96cbb50fa` |
| `SGDiam/DrumSpec.lean` | `f585fa53ade0170b85a9a6b6e54d6da9ce7bdfb5db31c22969fa5078b5e276ff` |
| `SGDiam/DrumDist.lean` | `afde08cd5bd59be92cd27b55c23d8b103590a5f386af57877cdee80227b56448` |
| `SGDiam/Thm11.lean` | `cc923dff0e62b5319e2bc3a9f104d29ad9319c2203253134eb40e665148b2652` |
| `SGDiam/Spec.lean` | `7bf3668d1cc50f972d14335a468bbef591a19cd57f5b4fa97d8ad02a43c3b900` |
| `SGCrit/Spec.lean` | `8afebd3c340c5df6f4e3bda7fb66440d2914005bc6c6111280345d5d9b5c821a` |
| `SGDiam.lean` (root) | `bb4127aa6cb5e59965ff4950df9150beccac16406fc55b9acdafa4c61452cb81` |
| `AxiomsCheck/SGDiamAxioms.lean` | `8f337839e054ab3e5ec29363408ddcf66b2dbaa561fa9d119a70c445c252ddab` |
| `lakefile.toml` | `ef00d69e478dd372e62fcb843db7dec6104714fb9801d8ff4e99bac369280815` |
| `lean-toolchain` (`leanprover/lean4:v4.35.0`) | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` |
| README draft | `dd384c1e08c3a6d07d743604a4d61d30221920d86a83ac468357468bb1067f37` |

I only grepped `SGDiam/Main.lean`, `SGDiam/Small.lean` and `SGDiam/Big.lean`, to check the theorem names and the README's description of the finite checks. I did not read `SGCrit/Basic.lean`, `Gen`, `BFS`, `Rot` or `Check`. They belong to the finite claims, which are outside this audit.

Compiler output read:
- A development build of the five files `SGCrit/Spec`, `SGDiam/Spec`, `DrumSpec`, `DrumDist` and `Thm11`. All exit codes were 0. It compiled earlier versions of `DrumDist.lean` (sha256 `0648c0c3…`) and `Thm11.lean` (sha256 `2b1e5adc…`) and gave three linter warnings.
- A clean build of all 15 modules, including the axiom check. Its manifest lists, for every file in the table above, the same sha256 that I computed for the file I read. All 15 exit codes are 0, and every compiler-output file is empty except the axiom-check output. The ten `#print axioms` lines all report `[propext, Classical.choice, Quot.sound]`: for `C1`, `C1'`, `C2`, `C2'`, `r3`, `small`, `lem22`, `quot`, `reducedDiam` and `thm11`. Each file was compiled directly with `lean`; `lake` was not used.

## Verdict

**SOUND WITH FIXES.** There are no MUST findings.

- The encoding of `D_h`, `γ` and `D'_h` is faithful to the note.
- `STDrumIso k` is exactly Theorem 2.1 of the note for the given `k`. I checked by hand that it holds for `k = 1` and `k = 2`.
- `stmt_lem22`, `stmt_quot`, `stmt_reducedDiam` and `stmt_thm11` are faithful to Lemma 2.2, equation (3), the conclusion of Section 3 and Theorem 1.1.
- The proofs are genuine. There is no `sorry`, axiom, `native_decide` or other escape, and every hypothesis is used.
- The README follows the three release rules.

The fixes are SHOULD-level corrections to the README: one inaccurate sentence about Mathlib's junk values, an overstated description of the Section 3 proof, an incomplete "Not formalized" list, and an unqualified title. A few NOTE-level items concern docstrings. Any edit to a `.lean` file, including a docstring, means the clean build and the axiom check must be run again before release. The README's build claims refer to the exact files compiled in that build.

## Findings

### SHOULD

**S1. README:19–21. The claim that every asserted value is positive is false for Lemma 2.2 and (3).**
The README says "every value asserted here is positive, so it is the usual distance or diameter". `stmt_lem22` asserts `(drum h).dist u v = drumDist h u v` for all `u, v`, including `u = v`, where the value is 0. `stmt_quot` has the same issue. The conclusion still holds, because both statements also assert connectivity (DrumSpec.lean:106, :111). Only the stated reason is wrong. The sentence was carried over from `SGDiam/Spec.lean`:16–18, where it is correct for the finite claims.
Suggested replacement for README:19–21, from "Distances and diameters" to "usual distance or diameter)":
> Distances and diameters are Mathlib's `SimpleGraph.dist` and `SimpleGraph.diam`; `D(G)` denotes the diameter of `G`. Mathlib's `dist` and `diam` are 0 for unreachable pairs and disconnected graphs. Lemma 2.2 and equation (3) below include the statement that the graph is connected, and every other distance or diameter asserted here is positive; so all of them are the usual distances and diameters.

**S2. README:75–78. The description of the Section 3 upper bound does not match the Lean proof.**
The README says `Thm11.lean` "carries out the upper bound of Section 3 (`4R ≤ X₁ + … = 3h − 2 + β(Δ) + β(h − Δ)`, with the case analysis on `k mod 4` and the remark that `X₂ = X₃` is impossible …)". The actual proof is different:
- `sec3_arith` (Thm11.lean:21–26) is a single `omega` call. Its hypotheses are `R ≤ X₁`, …, `R ≤ X₄`, the specifications of `β(Δ)` and `β(h − Δ)`, and `c ≤ h`. It concludes `4R ≤ 3h`.
- The Lean source contains no explicit sum identity, no case split on `k mod 4` and no lemma `X₂ ≠ X₃`. `omega` re-derives these facts internally.
- The proof also does not use the note's conditions on admissible triples (`a + t ≤ h − 1`, `a + t ≡ h + 1 (mod 2)`). An unused hypothesis `hst` was removed after the development build, and I confirmed by hand that the arithmetic holds without it (see Q4).

`4R ≤ 3h` is exactly what is needed, since `noteFormula (h − 1) = ⌊3h/4⌋` (Thm11.lean:58–66).
Suggested replacement for README:75–78, from "`lean/SGDiam/Thm11.lean` carries out" to "(`diam_eq_of_iso`).":
> `lean/SGDiam/Thm11.lean` proves the upper bound of Section 3 in the form `4R ≤ 3h`, where `R` is the distance of two classes, so `R ≤ ⌊3h/4⌋ = ⌈3(h − 1)/4⌉`. It derives this from the four inequalities `R ≤ X₁, …, R ≤ X₄` and the definition of `β` with one call of the decision procedure `omega`. That call takes the place of the note's summation `X₁ + X₂ + X₃ + X₄ = 3h − 2 + β(Δ) + β(h − Δ)`, its case analysis on `k mod 4` and the remark that `X₂ = X₃` is impossible for `0 < Δ < h`; the conditions on the triples `(a, t, Δ)` that occur are not needed. The file then checks the four families of pairs in the table of Section 3 and transfers the diameter along the isomorphism `STDrumIso k` (`diam_eq_of_iso`).

**S3. README:92–99. The "Not formalized" list is incomplete.**
The list covers Theorem 2.1, Section 4, Conjecture 5.2 and some values of Table 1 and Corollary 5.1. These claims of the note are also not formalized and are not listed:
- the identity `D(SG(2k+1,k)) − D(SG(2k+2,k)) = ⌊k/4⌋` (main.tex:58), which also needs `SG(2k+1,k) = C_{2k+1}`;
- Remark 3.1 (main.tex:135–137): the analysis of the gap in the proof of Theorem 6 of Ledezma et al., and the computer checks reported there. Lemma 2.2 and the computation of Section 3 are proved here for every `h ≥ 2`, but Theorem 1.1 for `13 ≤ k ≤ 22` holds here only from the named input;
- the Section 5 claims outside Table 1 and Corollary 5.1 (main.tex:268–274): the check of Conjecture 5.2 for `31 ≤ k ≤ 45`, `D(SG(54,25)) = 12`, and the consistency of Table 1 with Conjecture 1 of Ledezma et al.;
- optionally, the properties of `γ` stated in Section 2 (main.tex:62): it is an automorphism with no fixed points, and `u` and `γ(u)` are never adjacent. Only `γ∘γ = id` is a Lean theorem (`drumGam_drumGam`, DrumSpec.lean:54). The definition of `D'_h` does not depend on these properties (see Q1). They do follow from `lem22` and `drumDist_gam_gam`, but they are not stated.

Suggested replacement for README:92–99:
> ## Not formalized
>
> - Theorem 2.1 of the note, the drum isomorphism of Simonyi and Tardos. It is the named input `STDrumIso k` of Theorem 1.1, so for `k > 12` Theorem 1.1 is proved here only from it.
> - The properties of `γ` stated in Section 2 (an automorphism without fixed points; `u` and `γ(u)` never adjacent) are not stated as theorems; only `γ ∘ γ = id` is (`drumGam_drumGam`). The definition of `D'_h` used here does not depend on them.
> - The identity `D(SG(2k+1,k)) − D(SG(2k+2,k)) = ⌊k/4⌋` in Section 1, which also uses `SG(2k+1,k) = C_{2k+1}`.
> - Remark 3.1: the discussion of the proof of Theorem 6 of Ledezma et al. and the computer checks reported there. Lemma 2.2 and the computation of Section 3 are proved here for all `h ≥ 2`; Theorem 1.1 for `13 ≤ k ≤ 22` only from the named input.
> - Section 4 (Proposition 4.1, Lemmas 4.2–4.6, Proposition 4.7, Theorem 4.8).
> - Conjecture 5.2, and the computations of Section 5 other than those above: the values in Table 1 and Corollary 5.1 not listed above (in particular the examples `(27,12)`, `(28,12)` and `(39,18)`, `(40,18)` of Corollary 5.1), the check of Conjecture 5.2 for `31 ≤ k ≤ 45`, the value `D(SG(54,25)) = 12`, and the consistency of Table 1 with Conjecture 1 of Ledezma et al.

**S4. README:1. The title claims a check of Theorem 1.1 without qualification.**
For `k > 12`, Theorem 1.1 is checked only from the named input. The first paragraph says so, but titles are often quoted on their own.
Suggested replacement:
> # SGDiam — Lean 4 check of "Diameters of Schrijver graphs" (Theorem 1.1 from one named input; finite claims with no named input)

### NOTE

**N1. README:25.** "These definitions are in `lean/SGDiam/Spec.lean`" follows a paragraph that also defines `SG(n,k)`, which is in `lean/SGCrit/Spec.lean`. Suggested: "`SG(n,k)` is defined in `lean/SGCrit/Spec.lean`, and equations (1) and (2) in `lean/SGDiam/Spec.lean`."

**N2. README:27–28.** "There is one: `SGDiam.STDrumIso k`". This is correct for the theorems of this package. However, the reproduced `SGCrit/Spec.lean`:17, :55–64 also contains `premise_LS` and `SchrijverBound`, which it calls named inputs; no theorem here uses them. Suggested: "The theorems of this package use exactly one: …".

**N3. README:33.** The heading says "Theorem 1.1 for every `k`"; it should say "for every `k ≥ 1`", as in README:41.

**N4. README:69.** Also translate the third term. Append: "and its term `(h − i) + (h − i')` reads `(h − 1 − i) + (h − 1 − i')`." Compare DrumSpec.lean:95–98.

**N5. README:74.** In Lean the potential on `D'_h` is `qpot`, defined as `[u] ↦ min (drumDist h u v) (drumDist h u (γ v))` (DrumDist.lean:326–335). It uses the formula, not the graph distance, and `quot` then rewrites with `lem22` (DrumDist.lean:412). Suggested: "for the function `[u] ↦ min {drumDist(u,v), drumDist(u,γ(v))}` (equal to `min {d(u,v), d(u,γ(v))}` by Lemma 2.2)".

**N6. README:107–108.** "are not part of this package". The definitions are shipped in `lean/SGCrit/Spec.lean`, but they are not used. Suggested: "belong to that formalization and are not used here; the module `SGCrit.Main` is not included."

**N7. README:11, :113–117 (placeholders).**
- `__TEXSHA__`: the audited note has sha256 `1c37c8488e3495e6185ae22bed487a26267ac43f2f4a3675727e12b96cbb50fa`.
- Clean-build figures:
  - total of per-file wall-clock times: about 250 s;
  - `Big`: 119.5 s (`SG(17,7)`, `SG(19,8)`, `SG(21,9)`, `SG(23,10)`, `SG(25,11)`);
  - `Small`: 15.0 s;
  - `DrumDist`: 75.0 s (elaboration, mostly `omega`);
  - `Thm11`: 9.0 s;
  - peak resident memory: 8,960,752 KiB, for `Big`, which is about 9.2 GB or 8.5 GiB.
- If `__KERNELTIME__` is set to the total, the phrase "most of it for `SG(23,10)` and `SG(25,11)`" is not supported, because `Big` as a whole is under half of the total. Either quote the `Small` + `Big` time (about 2¼ min) as the kernel checks, or reword.
- `BUILD_ORDER.txt` and `build_final/` should be the order and output of the clean build, whose sha256 manifest matches the audited files.
- Vertex counts check out: `SG(23,10)` has `23·22 = 506` vertices and `SG(25,11)` has `25·26 = 650`.

**N8. DrumSpec.lean:21–23 (docstring).** "the statements below also assert connectivity". This is literally true of `stmt_lem22` and `stmt_quot` only. `stmt_reducedDiam` and `stmt_thm11` assert a positive diameter (`noteFormula k ≥ 1` for `k ≥ 1`), which implies connectivity. Suggested, only together with a rebuild: "`stmt_lem22` and `stmt_quot` also assert connectivity, and the diameters asserted in `stmt_reducedDiam` and `stmt_thm11` are positive, which implies connectivity; so these are the usual distances and diameters."

**N9. Thm11.lean:6–8 (module docstring).** It has the same overstatement as S2: "and the case analysis on `k mod 4`, including the remark …". If the file is rebuilt anyway, reword it in line with S2. Otherwise fixing the README is enough.

**N10. SGDiam.lean:7–8 (docstring).** "the results are collected in `SGDiam.Main` and `SGDiam.Thm11`". In fact `lem22` and `quot` are in `SGDiam.DrumDist`; `Thm11` only imports them. This is harmless. If the file is rebuilt, say: "… in `SGDiam.Main`, `SGDiam.DrumDist` (`lem22`, `quot`) and `SGDiam.Thm11` (`reducedDiam`, `thm11`)".

**N11. SGDiam/Spec.lean:27–28.** Its "Not formalized" sentence has the same gaps as S3. This is optional, and should only be done together with a rebuild.

**N12. Build evidence.**
- The development build compiled earlier versions of `DrumDist.lean` and `Thm11.lean`. Its three warnings are fixed in the audited files:
  - DrumDist.lean:315 and :403 now use `have`, where the linter had flagged `haveI`;
  - `sec3_arith` (Thm11.lean:21) no longer has the unused `hst`, and its only caller (Thm11.lean:46) passes no such argument.
- The clean build covers exactly the audited files.
- `lakefile.toml` (Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, default targets `SGCrit`, `SGDiam`, `AxiomsCheck`) agrees with README:113. The `lake` route has not been exercised; README:113–118 says so correctly.

**N13. Release rules.**
- Grep over the README draft and the new modules finds none of the phrases that the release wording rules exclude.
- README:27 and DrumSpec.lean:10 say "taken as an explicit hypothesis". This is singular, describes how a named input enters a theorem, and matches the release wording.
- The README contains no internal project codes, machine names or local paths.
- It does not claim that `lake build` was run (README:113–114 says the opposite).
- The identifier `premise_LS` occurs only in the reproduced `SGCrit/Spec.lean`, not in README text.

**N14. Theorem 2.1 itself.** I could not compare the note's `D'_h` with the source paper offline. The evidence that the note, and hence `STDrumIso k`, is right is as follows:
- explicit isomorphisms for `k = 1, 2` (Q2);
- matching vertex counts and degree multisets for every `k`, and matching complete-bipartite structure on the end layers and the lump vertices (Q2);
- the kernel-checked `small` gives `D(SG(2k+2,k)) = noteFormula k = D(D'_{k+1})` for `k ≤ 12`, as the isomorphism requires.

## Details

### Q1. Encoding (DrumSpec.lean:33–84)

Each part of the encoding agrees with the note, main.tex:62:

| Note | Lean | Agreement |
|---|---|---|
| Vertex set `[h] × ℤ_{2h}` | `Fin h × Fin (2*h)` | Layer `i` of the note is `i − 1`; columns are the residues `0, …, 2h − 1`. |
| Horizontal edges `(i,j)(i,j±1)` | `drumRel` first disjunct: `u.1 = v.1 ∧ (u.2.val + 1) % (2*h) = v.2.val` (L34) | Addition is on naturals mod `2h`, not Fin addition. `fromRel` symmetrizes, so both `j ± 1` are present, including the wrap-around `2h − 1 ↔ 0`. |
| Vertical edges `(i,j)(i±1,j)` | second disjunct: `u.2 = v.2 ∧ u.1.val + 1 = v.1.val` (L35) | Symmetrized. |
| Long edges: `i ∈ {1,h}` and `j − j'` odd | third disjunct: `u.1 = v.1 ∧ (u.1.val = 0 ∨ u.1.val + 1 = h) ∧ (u.2.val + v.2.val) % 2 = 1` (L36) | Layers `0` and `h − 1` are the note's `1` and `h`. Since `2h` is even, the parity of `j − j'` in `ℤ_{2h}` is well defined and equals the parity of `j.val + j'.val`. As in the note, the set also contains the pairs `j' = j ± 1`. |
| `γ(i,j) = (h + 1 − i, j + h)` | `drumGam`: `(u.1.rev, (u.2.val + h) % (2*h))` (L43–44) | `Fin.rev i = h − (i + 1)`, which is the note's `h + 1 − i` in 0-indexed form. |
| Classes `{u, γ(u)}` | `drumSetoid`: `v = u ∨ v = γ u` (L66–77) | The equivalence proof uses `drumGam_drumGam`. Since `γ` has no fixed points (`j + h ≢ j mod 2h`), every class has exactly two elements, so there are `h²` classes. |
| Quotient adjacency: some representatives adjacent | `reducedDrum`: `fromRel` of `∃ u v, [u] = p ∧ [v] = q ∧ (drum h).Adj u v` (L82–84) | Matches the note's rule. |

`fromRel` symmetrizes and requires distinct endpoints. In neither graph does this remove anything:
- In `drum h`, no `drumRel` pair is a loop when `h ≥ 1`. We have `(j+1) % 2h ≠ j`, `i + 1 ≠ i`, and `j + j` is even.
- In `reducedDrum h`, a class would be related to itself only if some `u` were adjacent to `u` or to `γ(u)`. By the formula, `d(u, γ u) ≥ 2` for `h ≥ 2`. With `Δ = h`, the terms are `T₁ ≥ h` and `T₂ = T₃ = h − 1 + β(h) ≥ 2`. So the distinctness requirement drops nothing, and `reducedDrum h` is exactly the note's quotient graph.
- Symmetrization is also harmless, because drum adjacency is already symmetric.

### Q2. `STDrumIso k` (DrumSpec.lean:122–123)

`STDrumIso k := Nonempty (SG (2*k+2) k ≃g reducedDrum (k+1))`. This is the standard Prop form of "`SG(2k+2,k)` is isomorphic to `D'_{k+1}`", which is Theorem 2.1 for that `k`.
- `SG` (SGCrit/Spec.lean:32–39) has as vertices the `k`-subsets of `Fin n` with no `i` such that both `i` and `(i+1) mod n` are in the set. Two vertices are adjacent when they are distinct and disjoint. This is the note's `SG(n,k)` shifted down by one.
- `thm11` uses the instance for its own `k` only.

**k = 1.**
- `SG(4,1)` consists of the four singletons, which are pairwise disjoint, so it is `K₄`.
- `drum 2`: both layers are end layers, but in `ℤ₄` the odd differences are `±1`, so the long edges are the horizontal ones. Hence `drum 2 = C₄ □ K₂ = Q₃`, and `γ(i,j) = (1 − i, j + 2)` is the antipodal map of the cube.
- The four classes `[(0,j)] = {(0,j),(1,j+2)}` are pairwise adjacent. For `[(0,0)]`, it meets `[(0,1)]` and `[(0,3)]` through horizontal edges and `[(0,2)] ∋ (1,0)` through a vertical edge; the other pairs are similar. So `reducedDrum 2 = K₄`, and `STDrumIso 1` holds.

**k = 2.**
- `SG(6,2)`, with elements in `Fin 6`, has 9 vertices:
  - `{a, a+3}` for `a = 0, 1, 2`;
  - `{a, a+2}` for `a ∈ ℤ₆`.
- `reducedDrum 3` has 9 classes:
  - `M_a = {(1,a),(1,a+3)}` for `a = 0, 1, 2`;
  - `P_j = {(0,j),(2,j+3)}` for `j ∈ ℤ₆`.
- Edges of `reducedDrum 3`:
  - The `M_a` form a triangle (horizontal edges in the middle layer).
  - `P_j` is adjacent to `P_{j±1}` and `P_{j+3}`, through horizontal and long edges in layers 0 and 2. This is the circulant `C₆(1,3) = K_{3,3}`, with even and odd `j` as the two sides.
  - `P_j` is adjacent to `M_{j mod 3}` only (vertical edges).
- The map `{a, a+3} ↦ M_a` and `{a, a+2} ↦ P_{a−2}` is an isomorphism:
  - `{a,a+3}` and `{b,b+3}` are disjoint iff `a ≢ b (mod 3)`. This gives the triangle.
  - `{a,a+2}` and `{b,b+2}` are disjoint iff `b − a` is odd. This gives `K_{3,3}`, and `P_{a−2} ~ P_{b−2}` iff `b − a ∈ {±1, 3}`.
  - `{a,a+2}` and `{b,b+3}` are disjoint iff `b ≡ a + 1 (mod 3)`. This matches `P_{a−2} ~ M_{(a−2) mod 3} = M_{(a+1) mod 3}`.
- Both graphs are 4-regular with 18 edges, so `STDrumIso 2` holds.

**Every k (necessary conditions).**
- Vertex counts: `|SG(2k+2,k)| = (k+1)²`, and `D'_{k+1}` has `h · 2h / 2 = (k+1)²` classes.
- Degrees in `SG(2k+2,k)`: a vertex has exactly two free edges.
  - In the `2k+2` "lump" vertices the two free edges are consecutive, and these vertices have degree `k + 2`.
  - The other `k² − 1` vertices have degree 4.
- Degrees in `D'_{k+1}`:
  - The `2h = 2k+2` end-layer classes have degree `h + 1 = k + 2`.
  - The `(h−2)h = k² − 1` interior classes have degree 4. I checked that no two neighbours of a vertex fall into the same class.
- Structure: the end-layer classes form `K_{h,h}`, through the long and horizontal edges of one end layer, and the lump vertices form `K_{k+1,k+1}` (main.tex Lemma 4.5(1)).

An encoding slip, such as the wrong parity for long edges or long edges in only one end layer, would break these degree counts. I found no encoding mistake that could make `STDrumIso k` false, and hence none that could make `thm11` vacuous.

### Q3. Statements (DrumSpec.lean:87–127; Spec.lean:51)

- **`colDist h j j'`** is `min(|j − j'|, 2h − |j − j'|)` for `j, j' < 2h`, which is `Δ(j,j') ∈ [0,h]`. `beta` matches `β`.
- **`drumFormula h i j i' j'`** is `min(|i − i'| + Δ, i + i' + β(Δ), (h−1−i) + (h−1−i') + β(Δ))`. With the note's `I = i + 1`, these terms are `|I − I'| + Δ`, `(I − 1) + (I' − 1) + β(Δ)` and `(h − I) + (h − I') + β(Δ)`. The natural-number subtractions are exact, because `i, i' < h`.
- **`stmt_lem22`**: for `h ≥ 2`, `drum h` is connected and `dist = drumDist` for all `u, v`. This is Lemma 2.2. Connectivity makes `dist` the true distance.
- **`stmt_quot`**: for `h ≥ 2`, `reducedDrum h` is connected and `dist [u] [v] = min(dist u v, dist u (γ v))`. This is (3). The right-hand side uses `(drum h).dist`, whose meaning as the true distance comes from the connectivity in `stmt_lem22`; both are proved.
- **`stmt_reducedDiam`**: for `h ≥ 2`, `(reducedDrum h).diam = noteFormula (h − 1)`. This is the conclusion of Section 3, the maximum of `min X_ℓ`. `noteFormula k = (3k+3)/4 = ⌈3k/4⌉` on naturals, and `noteFormula (h−1) = ⌊3h/4⌋`.
- **`stmt_thm11`**: for `k ≥ 1`, `STDrumIso k → (SG (2k+2) k).diam = noteFormula k`. This is Theorem 1.1 with the named input.
- **Ranges.** `h ≥ 2` and `k ≥ 1` match the note: Section 2 has `h ≥ 2`, and Theorems 1.1 and 2.1 have `k ≥ 1`.
- **Junk values.** Mathlib's `diam` is `ediam.toNat`. Both asserted diameters are at least 1, because `noteFormula 1 = 1` and `noteFormula` is monotone. A diameter of at least 1 forces `ediam ≠ ⊤` and a nonempty vertex type, hence connectivity. On these finite graphs it is then the usual maximum distance. So no statement can hold through a junk value.

### Q4. Proofs (DrumDist.lean, Thm11.lean)

**No escapes.**
- Grep over the three new modules finds no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque` or `set_option`.
- The clean build's axiom report gives only `propext`, `Classical.choice` and `Quot.sound` for `lem22`, `quot`, `reducedDiam` and `thm11`. This rules out `sorryAx` and `Lean.ofReduceBool`.
- Each proved statement is exactly its `stmt_*`: `theorem lem22 : stmt_lem22` and so on.

**`edist_eq_of_potential` (L22–58).** The hypotheses are:
- `φ x = 0 → x = b`;
- `φ b = 0`;
- `Adj x y → φ x ≤ φ y + 1`;
- `0 < φ x → ∃ y, Adj x y ∧ φ y + 1 ≤ φ x`.

The proof:
- Induction on walks gives `φ u ≤ length + φ v`, so every walk to `b` has length at least `φ x`.
- Strong descent gives a walk of length at most `φ x`.
- A walk realizing `edist` is then pinned to length `φ x`.

All four hypotheses are used. The lemma is correct and standard.

**`formula_lip` (L154–175).** It proves `f(a,j) ≤ f(a',j') + 1` for `NatAdj`. `NatAdj` is symmetric, so this gives `|Δf| ≤ 1` along edges.
- Horizontal edges change `Δ` by exactly 1 (`colDist_step`; even cycle) and `β` by at most 1.
- Vertical edges change each term by at most 1.
- Long edges join columns of opposite parity, so `β(Δ) ≤ β(Δ') + 1` (`colDist_par`, `beta_par`). In layer 0 the first term at the new vertex is at least the second, `b + Δ' ≥ b + β(Δ')` by `beta_le`, so the minimum moves by at most 1. Layer `h − 1` is symmetric.

I re-derived all three cases by hand.

**`formula_desc` (L178–218).** It proves the existence of a `NatAdj` neighbour with `f' + 1 ≤ f` whenever `f > 0`. The proof splits on which term is minimal:
- **First term minimal:** step vertically toward layer `b`, or along the column cycle toward `l` (`colDist_desc`).
- **Second term minimal:** step down a layer. In layer 0:
  - if `Δ` is odd, jump by a long edge to `(0,l)`;
  - if `Δ` is even and positive, jump to a neighbour of `l`, which has the right parity;
  - `Δ = 0` contradicts the case assumption.
- **Third term minimal:** symmetric.

With `formula_lip`, the drop is exactly 1. `natAdj_of_adj` and `adj_of_natAdj` (L222–263) prove that `NatAdj`, together with distinctness, is exactly `(drum h).Adj`. `drumDist_desc` obtains distinctness from the strict drop. So the potential argument runs on the real graph.

**`drumDist_eq_zero` (L278–285)** shows that the formula vanishes only at the target: every term being 0 forces the same layer and `Δ = 0`. `drumDist_self` gives `φ(b) = 0`.

**Equation (3).** `qpot` is well defined on classes by `drumDist_gam_gam` and `drumDist_gam_left`. `qpot_lip`, `qpot_desc` and `qpot_eq_zero` lift the three properties to `D'_h`. In `qpot_desc`, the new class differs from the old one because `qpot` drops. `quot` then rewrites with `lem22`. This replaces the note's lifting argument and yields the same statement.

**`sec3_arith` / `sec3_upper` / `qpot_le` (Thm11.lean:21–66).** I verified `sec3_arith` by hand, with no admissibility hypothesis. Adding the four bounds gives `4R ≤ 3h − 2 + B`.
- If `B ≤ 2`, then `4R ≤ 3h` directly.
- If `B = 3`, then `h` is odd and `4R ≤ 3h + 1`. Equality would make all four bounds tight, which forces `2t = c + b₁ − 1`. That is impossible for `b₁ = 1` with `c` odd, and for `b₁ = 2` with `c` even.
- If `B = 4`, then `h` is even. `3h + 1` is odd, and `4R = 3h + 2` again forces `2t = c + 1` with `c` even, which is impossible.

`sec3_upper` instantiates `s = |a − b|` and `t = |a + b − (h − 1)|`. Each of the four `omega` side goals follows from the min-bounds; I checked them by hand. `qpot_le` turns `4R ≤ 3h` into `R ≤ (3(h−1)+3)/4`.

**`exists_far` (L70–88).** Write `h − 1 = 4q + r` and `m = 2q + ⌈r/2⌉`, and take `u = (3q + r, 0)` and `v = (m, m)` (0-indexed). Then `(a, t, Δ) = (|3q + r − m|, |m − q|, m)`. For `r = 0, 1, 2, 3` this gives `(q,q,2q)`, `(q,q+1,2q+1)`, `(q+1,q+1,2q+1)` and `(q+1,q+2,2q+2)`, which are exactly the rows of the table in main.tex:120–132. The case `k = 4q` with `q = 0` is excluded by `h ≥ 2`. Spot check `h = 2`: the two formula values are 1 and 2, the minimum is 1, and `noteFormula 1 = 1`.

**`reducedDiam`, `diam_eq_of_iso`, `thm11`.**
- The upper bound uses `ediam_le_of_edist_le`; the lower bound uses `edist_le_ediam` and `exists_far`. The diameter is `toNat` of the common value.
- `edist_iso_le` maps walks along the isomorphism, so the `ediam` values are equal.
- `thm11` uses `hk` to get `2 ≤ k + 1` and destructures `STDrumIso k`.

There are no unused or trivializing hypotheses.

### Q5. README draft

Accurate as written:
- the theorem and statement names (`lem22`, `quot`, `reducedDiam`, `thm11`, `small`, `C1`, `C1'`, `C2`, `C2'`, `r3`);
- which results have no named input (Lemma 2.2, (3), Section 3, and the finite claims) and which use the named input (Theorem 1.1 for every `k ≥ 1`);
- the description of the encoding (README:64–69);
- the potential method (README:71–75);
- the toolchain and Mathlib commit;
- the axiom report;
- the statement that the recorded build compiled each file with `lean` and not with `lake`, with no errors and no warnings. This matches the clean build of the audited sources.

Findings for the README are S1–S4 and N1–N7 above. The release rules are met (N13).
