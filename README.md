# SGDiam — Lean 4 check of "Diameters of Schrijver graphs" (Theorems 1.1 and 2.1 for every k ≥ 1 and the finite claims, with no named input)

A Lean 4 / Mathlib check of the note below, with no named input: Theorem 1.1 for every `k ≥ 1`, through the drum
model and including Theorem 2.1 (the drum isomorphism of Simonyi and Tardos); the failure of equation (1) at `k = 6`
and `k = 10`; the first two examples of Corollary 5.1; and the first values in Table 1 for `r = 3`. Theorem 1.1 for
`1 ≤ k ≤ 12` is also checked by computation.

> Tejasvi Singh Tomar, *Diameters of Schrijver graphs* (2026). Zenodo `10.5281/zenodo.25545048`.

Theorem, lemma, equation, corollary, conjecture and table numbers refer to that note. The Lean statements were compared with
the version whose `main.tex` has sha256 `1c37c8488e3495e6185ae22bed487a26267ac43f2f4a3675727e12b96cbb50fa`.

License: Apache-2.0 (see `LICENSE`).

## Results

The cycle `C_n` has vertex set `Fin n = {0, …, n−1}`; the note represents `[n]` by `1, …, n`, so every element is
shifted down by one. The vertices of the Schrijver graph `SG(n,k)` are the independent `k`-subsets of `C_n`, and two
vertices are adjacent when they are disjoint. Distances and diameters are Mathlib's `SimpleGraph.dist` and
`SimpleGraph.diam`; `D(G)` denotes the diameter of `G`. Mathlib's `dist` and `diam` are 0 for unreachable pairs and
disconnected graphs. Lemma 2.2 and equation (3) below include the statement that the graph is connected, and every
other distance or diameter asserted here is positive; so all of them are the usual distances and diameters.
Equation (1) of the note is the value
`D(SG(2k+2,k)) = ⌊3k/4⌋ + (k mod 2)` for `k ≥ 3` stated in Theorem 6 of A. V. Ledezma, A. Pastine, P. Torres and
M. Valencia-Pabon, *On the diameter of Schrijver graphs* (arXiv:2112.01884v2; Theorem 5 of the journal version,
Discrete Applied Mathematics 350 (2024) 15–30); equation (2) is their Conjecture 2,
`D(SG(2k+r,k)) − D(SG(2k+r+1,k)) ∈ {0, 1}` for `2 ≤ r ≤ k − 2`. `SG(n,k)` is defined in `lean/SGCrit/Spec.lean`,
and equations (1) and (2) in `lean/SGDiam/Spec.lean`.

No theorem of this package has a named input (a result not formalized here, taken as an explicit hypothesis). Theorem
2.1 of the note, by which `SG(2k+2,k)` is isomorphic to the reduced drum `D'_{k+1}` (G. Simonyi and G. Tardos, *On
4-chromatic Schrijver graphs: their structure, non-3-colorability, and critical edges*, Acta Math. Hungar. 161 (2020),
583–617, Theorem 4 in the numbering of arXiv:1912.03724v1), is the `Prop`-valued definition `SGDiam.STDrumIso k`:
`SGDiam.thm11` derives Theorem 1.1 from it, and `SGDiam.st` proves it for every `k ≥ 1`.

**Theorem 1.1 for every `k ≥ 1`, through the drum model** (definitions and statements in `lean/SGDiam/DrumSpec.lean`
and `lean/SGDiam/IsoSpec.lean`):
- **Lemma 2.2**, with no named input: `SGDiam.lem22 : SGDiam.stmt_lem22`. For `h ≥ 2` the drum `D_h` is connected,
  and the distance of `(i,j)` and `(i',j')` is `min {|i − i'| + Δ, (i − 1) + (i' − 1) + β(Δ), (h − i) + (h − i') + β(Δ)}`
  with `Δ = Δ(j,j')`.
- **Equation (3)**, with no named input: `SGDiam.quot : SGDiam.stmt_quot`. For `h ≥ 2` the reduced drum `D'_h` is
  connected, and the distance of the classes of `u` and `v` is `min {d_{D_h}(u,v), d_{D_h}(u,γ(v))}`.
- **Section 3**, with no named input: `SGDiam.reducedDiam : SGDiam.stmt_reducedDiam`. `D(D'_h) = ⌈3(h − 1)/4⌉` for
  `h ≥ 2`.
- **Theorem 1.1 from Theorem 2.1**: `SGDiam.thm11 : SGDiam.stmt_thm11`. For `k ≥ 1`, `STDrumIso k` implies
  `D(SG(2k+2,k)) = ⌈3k/4⌉`.
- **Theorem 2.1**, with no named input: `SGDiam.st : SGDiam.stmt_st`. `STDrumIso k` holds for every `k ≥ 1`.
- **Theorem 1.1 for every `k ≥ 1`**, with no named input: `SGDiam.thm11_all : SGDiam.stmt_thm11_all`.
  `D(SG(2k+2,k)) = ⌈3k/4⌉`.

**The finite claims** (statements in `lean/SGDiam/Spec.lean`), all with no named input:
- **Theorem 1.1 for `1 ≤ k ≤ 12`**: `SGDiam.small : SGDiam.stmt_small`. `D(SG(2k+2,k)) = ⌈3k/4⌉`.
- **Equation (1) fails at `k = 6`**: `SGDiam.C1 : SGDiam.stmt_C1`. The vertices `{1,3,5,7,9,12}` and
  `{2,4,7,9,11,14}` of `SG(14,6)` (named in the note) are at distance 5, and `D(SG(14,6)) = 5`, while (1) gives 4.
  Hence (1) is false as a statement for all `k ≥ 3`.
- **Equation (1) fails at `k = 10`**: `SGDiam.C1' : SGDiam.stmt_C1'`. The vertices `{1,3,5,7,9,11,13,15,18,20}` and
  `{1,3,5,7,10,12,14,16,18,21}` of `SG(22,10)` (found by computer search; the note does not list them) are at
  distance 8, and `D(SG(22,10)) = 8`, while (1) gives 7.
- **Equation (2) is false; the first example of Corollary 5.1**: `SGDiam.C2 : SGDiam.stmt_C2`. `D(SG(22,10)) = 8`
  and `D(SG(23,10)) = 6`. Hence (2) is false as a statement for all `2 ≤ r ≤ k − 2`.
- **The second example of Corollary 5.1**: `SGDiam.C2' : SGDiam.stmt_C2'`. `D(SG(24,11)) = 9`, which is also the
  value given by (1), and `D(SG(25,11)) = 7`; so (2) fails at `(k, r) = (11, 2)`.
- **The first values in Table 1 for `r = 3`**: `SGDiam.r3 : SGDiam.stmt_r3`. `D(SG(2k+3,k)) = 5, 6, 6, 6, 7` for
  `k = 7, 8, 9, 10, 11`, consistent with Conjecture 5.2.

`#print axioms` for these twelve theorems reports `[propext, Classical.choice, Quot.sound]`
(`lean/AxiomsCheck/SGDiamAxioms.lean`).

## The drum model

The drum `D_h` has vertex set `Fin h × Fin (2h)`: its layers `0, …, h − 1` are the layers `1, …, h` of the note, and
its columns `Fin (2h)` represent `ℤ_{2h}`, with addition modulo `2h`. Its edges (`drumRel`) are those of
`P_h □ C_{2h}` and the pairs in the first or the last layer whose columns differ by an odd number. The involution
`γ(i,j) = (h + 1 − i, j + h)` of the note is `drumGam`, and the reduced drum `reducedDrum h` is the quotient by `γ`:
its vertices are the classes `{u, γ(u)}`, two classes being adjacent when some of their representatives are. The
right-hand side of Lemma 2.2 is `drumDist`; with layers starting at `0`, its term `(i − 1) + (i' − 1)` reads `i + i'`,
and its term `(h − i) + (h − i')` reads `(h − 1 − i) + (h − 1 − i')`.

Lemma 2.2 is proved by local checks in place of the note's analysis of a shortest path: the formula changes by at
most one along every edge, drops by one along some edge at every vertex other than the target, and vanishes only at
the target, and such a function is the distance to the target (`edist_eq_of_potential` in
`lean/SGDiam/DrumDist.lean`). The same argument on `D'_h`, for the function
`[u] ↦ min {drumDist(u,v), drumDist(u,γ(v))}` of the class `[u]` (equal to `min {d(u,v), d(u,γ(v))}` by Lemma 2.2),
gives (3). `lean/SGDiam/Thm11.lean` proves the upper bound of Section 3 in the form `4R ≤ 3h`, where `R` is the
distance of two classes, so `R ≤ ⌊3h/4⌋ = ⌈3(h − 1)/4⌉`. It derives this from the four inequalities
`R ≤ X₁, …, R ≤ X₄` and the definition of `β` with one call of the decision procedure `omega`. That call takes the
place of the note's summation `X₁ + X₂ + X₃ + X₄ = 3h − 2 + β(Δ) + β(h − Δ)`, its case analysis on `k mod 4` and the
remark that `X₂ = X₃` is impossible for `0 < Δ < h`; the conditions on the triples `(a, t, Δ)` that occur are not
needed. The file then checks the four families of pairs in the table of Section 3 and transfers the diameter along
the isomorphism `STDrumIso k` (`diam_eq_of_iso`).

## The isomorphism

For the drum vertex `(i, j)` (layer `0 ≤ i ≤ k`, column `j < n = 2k + 2`), `stab k (i, j)` (`lean/SGDiam/DrumIso.lean`)
is the set of `x` whose offset `e = (x − j + i) mod n` is even with `2 ≤ e ≤ 2i` or odd with `e ≥ 2i + 3`: the points
of one parity on one arc of `C_n` and of the other parity on the complementary arc. It is an independent `k`-set, it
is the same for `u` and `γ(u)`, and it defines the map `Phi` from the vertices of `D'_{k+1}` to those of `SG(2k+2,k)`.
- `Phi` is injective: the two points `x` with `x` and `x + 1` outside `stab k u` have offsets `0` and `2i + 1`
  (`dbl_stab`, `stab_inj`).
- `Phi` is surjective: an independent `k`-set of `C_{2k+2}` has exactly two such points (`card_dbl`), at odd distance
  (`dbl_parity`), and it is determined by them (`eq_of_dbl`, `stab_surj`).
- Adjacent drum vertices have disjoint sets (`disj_of_adj`). Conversely, an independent `k`-set disjoint from
  `stab k u` is the complement of `stab k u` minus two points, and it contains at most one point of each pair of
  consecutive points of that complement. If the layer of `u` is less than `k`, it is the set of a neighbour of `u`
  (`nbr_class`); for `u` in layer `k`, `Phi_adj` applies this to `γ(u)`, which lies in layer `0` and has the same set.

This gives the isomorphism `drumIso` and Theorem 2.1 (`st`), and with `thm11` Theorem 1.1 for every `k ≥ 1`
(`thm11_all`).

## The computations for the finite claims

`lean/SGDiam/Gen.lean` encodes vertices as bitmasks and lists the bitmasks of all vertices of `SG(n,k)` with a
recursive generator, proved complete and sound. `lean/SGDiam/BFS.lean` defines breadth-first search from one vertex,
with bitsets over that list, and proves that it computes the balls of `SG(n,k)`. `lean/SGDiam/Rot.lean` proves that
rotations of `C_n` are graph homomorphisms of `SG(n,k)` whose inverses are rotations, so they preserve distances.
`lean/SGDiam/Check.lean` defines a Boolean check for `D(SG(n,k)) = D`: every vertex is a rotation of one of a given
list of representatives; breadth-first search from each representative reaches every vertex within `D` steps; and a
given pair of vertices is at distance exactly `D`. It proves that the check implies `D(SG(n,k)) = D`.
`lean/SGDiam/Small.lean` and `lean/SGDiam/Big.lean` evaluate these checks in the kernel with `decide +kernel` (no
`native_decide`). The representatives and pairs were found by a separate script and are not trusted.

## Not formalized

- The properties of `γ` stated in Section 2 (an automorphism without fixed points; `u` and `γ(u)` never adjacent)
  are not stated as theorems; only `γ ∘ γ = id` is (`drumGam_drumGam`). The definition of `D'_h` used here does
  not depend on them.
- The identity `D(SG(2k+1,k)) − D(SG(2k+2,k)) = ⌊k/4⌋` in Section 1, which also uses `SG(2k+1,k) = C_{2k+1}`; with
  `thm11_all`, the missing ingredient is `D(SG(2k+1,k)) = k`.
- The comparison of (1) with Theorem 1.1 for general `k` (Section 1 and the abstract): the two values agree when `k`
  is odd or divisible by 4, and (1) is one less when `k ≡ 2 (mod 4)`. Only `k = 6`, `10` and `11` are checked here
  (`C1`, `C1'`, `C2'`); with `thm11_all` the general statement is elementary arithmetic, but it is not stated.
- Remark 3.1: the discussion of the proof of Theorem 6 of Ledezma et al. and the computer checks reported there.
  Lemma 2.2 and the computation of Section 3 are proved here for all `h ≥ 2`, and Theorem 1.1 for all `k ≥ 1`.
- Section 4 (Proposition 4.1, Lemmas 4.2–4.6, Proposition 4.7, Theorem 4.8).
- Conjecture 5.2, and the computations of Section 5 other than those above: the values in Table 1 for `r ≥ 3` and
  in Corollary 5.1 not listed above (in particular the examples `(27,12)`, `(28,12)` and `(39,18)`, `(40,18)` of
  Corollary 5.1), the check of the formula of Conjecture 5.2 for `31 ≤ k ≤ 45`, the value `D(SG(54,25)) = 12`, and the
  consistency of Table 1 with Conjecture 1 of Ledezma et al. (The row `r = 2` of Table 1 lists `⌈3k/4⌉` for
  `6 ≤ k ≤ 22` and is covered by `thm11_all`.)

## Contents

- `lean/SGDiam/` and `lean/SGDiam.lean`: the formalization; `Spec`, `Gen`, `BFS`, `Rot`, `Check`, `Small`, `Big` and
  `Main` for the finite claims, and `DrumSpec`, `DrumDist`, `Thm11`, `IsoSpec` and `DrumIso` for Theorem 1.1 through
  the drum model.
- `lean/SGCrit/Spec.lean` and `lean/SGCrit/Basic.lean`: reproduced unchanged from the Lean formalization of the note
  "Edges at regular vertices of Schrijver graphs are critical". This package uses only `SG`, `SGVert`, `CycIndep`,
  `cycSucc`, its inverse `cycPred`, the rotations `rot`, `rotSet` and lemmas about them. The other definitions and statements there belong
  to that formalization and are not used here; the module `SGCrit.Main` mentioned there is not included.
- `lean/AxiomsCheck/SGDiamAxioms.lean`: the axiom check.

## Building

Lean `v4.35.0` (`lean/lean-toolchain`) and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. The recorded
build did not use `lake`: it compiled each file directly with `lean`, in the dependency order of
`lean/BUILD_ORDER.txt`, against a prebuilt Mathlib at that commit, with no errors and no warnings (compiler output in
`build_final/`). The kernel checks take about 2 minutes in total, most of it for the five graphs `SG(2k+3,k)`,
`7 ≤ k ≤ 11` (204 to 650 vertices), with a peak memory of about 8.5 GiB. Elaborating `DrumIso` takes about
2 minutes and `DrumDist` about 1 minute (mostly `omega`); the per-file compile times add up to about 5 minutes. `lean/lakefile.toml` is provided for convenience
(`lake exe cache get && lake build`).

## Review

The statements and proofs were reviewed by independent auditors that did not write the code: the finite claims in
`audits/AUDIT_1.md` (response `audits/AUDIT_1_RESPONSE.md`), the modules `DrumSpec`, `DrumDist` and `Thm11` with
the README in `audits/AUDIT_2.md` (response `audits/AUDIT_2_RESPONSE.md`), and the modules `IsoSpec` and `DrumIso`,
the docstrings changed with them, and this README in `audits/AUDIT_3.md` (response `audits/AUDIT_3_RESPONSE.md`).

## Acknowledgement

Generative AI tools were used to write code, run analyses and draft text; the author directed the work and takes full
responsibility for its content. The audit reports in `audits/` are independent readings of the Lean sources against
the note by AI agents that did not write the code.
