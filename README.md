# SGDiam — Lean 4 check of "Diameters of Schrijver graphs" (Theorems 1.1, 1.2, 1.3, 2.1 and 4.3 and the finite claims, with no named input)

A Lean 4 / Mathlib check of the note below, with no named input: Theorem 1.1 for every `k ≥ 1`, through the drum model
and including Theorem 2.1 (the drum isomorphism of Simonyi and Tardos); Theorem 1.2 (`D(SG(2k+r+1,k)) ≤ D(SG(2k+r,k))`
for `r ≥ 2` and `k ≤ 3r + 4`); Theorem 1.3 (an upper bound for `D(SG(2k+3,k))`, and the case `r = 2` of Conjecture 1
of Ledezma, Pastine, Torres and Valencia-Pabon for every `k ≥ 1`); Proposition 4.1 and Theorem 4.3 (a lower and an
upper bound for `D(SG(2k+r,k))`, both of order `k/r`); Corollary 4.4 (`D(SG(2k+r,k)) = 4` for `2⌈k/3⌉ ≤ r ≤ k − 3`);
the statements of Section 1 on `SG(2k+1,k)` and on equation (1); the failure of equation (1) at `k = 6` and `k = 10`;
the first two examples of Corollary 7.1; and the first values in Table 1 for `r = 3`. Theorem 1.1 for `1 ≤ k ≤ 12` is
also checked by computation.

> Tejasvi Singh Tomar, *Diameters of Schrijver graphs* (2026), version 2. Zenodo `10.5281/zenodo.25596866`.

Theorem, lemma, equation, corollary, conjecture and table numbers refer to version 2 of that note. (Version 2 adds
Theorems 1.2 and 1.3 and their proofs in Sections 5 and 6, and replaces the upper bound of Section 4, Theorem 4.8 of
version 1, by the stronger Theorem 4.3, with Corollary 4.4. The computations, Section 5 of version 1, are Section 7,
so Corollary 5.1 and Conjecture 5.2 of version 1 are Corollary 7.1 and Conjecture 7.2.) The Lean statements were
compared with the version whose `main.tex` has sha256 `acc4615e0b0ef8ab5f410bbac8b5b48aa08c5816572a59a734d20354f92f827f`.

Version 2 of this record accompanies version 2 of the note. It adds Theorems 1.2, 1.3 and 4.3, Proposition 4.1,
Corollary 4.4 and the statements of Section 1 on `SG(2k+1,k)` and on equation (1) (`lean/SGDiam/SpecMono.lean`,
`lean/SGDiam/SpecR3.lean`, `lean/SGDiam/SpecUpper.lean`, `lean/SGDiam/SpecLower.lean`, `lean/SGDiam/Mono/`,
`lean/SGDiam/R3/`). The Lean files of version 1 are unchanged, except the root module `lean/SGDiam.lean`, the axiom
check, and the documentation strings of `lean/SGDiam/Spec.lean` and `lean/SGDiam/Main.lean` (the numbers of version 2
of the note, and in `Spec` the list of what is not formalized).

License: Apache-2.0 (see `LICENSE`).

## Results

The cycle `C_n` has vertex set `Fin n = {0, …, n−1}`; the note represents `[n]` by `1, …, n`, so every element is
shifted down by one (in Section 4 the note uses `0, …, n−1` for the upper bound, as here). The vertices of the
Schrijver graph `SG(n,k)` are the independent `k`-subsets of `C_n`, and two vertices are adjacent when they are
disjoint. Distances and diameters are Mathlib's `SimpleGraph.dist` and `SimpleGraph.diam`; `D(G)` denotes the diameter
of `G`. Mathlib's `dist` and `diam` are 0 for unreachable pairs and disconnected graphs. Lemma 2.2 and equation (3)
below include the statement that the graph is connected; the inequalities for diameters below are accompanied by a
proof that `SG(n,k)` is connected for `n ≥ 2k ≥ 2` (`SGDiam.Mono.connected`); and every other distance or diameter
asserted here is positive. So all of them are the usual distances and diameters. Equation (1) of the note is the value
`D(SG(2k+2,k)) = ⌊3k/4⌋ + (k mod 2)` for `k ≥ 3` stated in Theorem 6 of A. V. Ledezma, A. Pastine, P. Torres and M.
Valencia-Pabon, *On the diameter of Schrijver graphs* (arXiv:2112.01884v2; Theorem 5 of the journal version, Discrete
Applied Mathematics 350 (2024) 15–30); equation (2) is their Conjecture 2, `D(SG(2k+r,k)) − D(SG(2k+r+1,k)) ∈ {0, 1}`
for `2 ≤ r ≤ k − 2`. Their Conjecture 1 says that `D(SG(2k+r,k))` is non-increasing in `r` for `r ≥ 1`. `SG(n,k)` is
defined in `lean/SGCrit/Spec.lean`, and equations (1) and (2) in `lean/SGDiam/Spec.lean`.

No theorem of this package has a named input (a result not formalized here, taken as an explicit hypothesis). Theorem
2.1 of the note, by which `SG(2k+2,k)` is isomorphic to the reduced drum `D'_{k+1}` (G. Simonyi and G. Tardos, *On
4-chromatic Schrijver graphs: their structure, non-3-colorability, and critical edges*, Acta Math. Hungar. 161 (2020),
583–617, Theorem 4 in the numbering of arXiv:1912.03724v1), is the `Prop`-valued definition `SGDiam.STDrumIso k`:
`SGDiam.thm11` derives Theorem 1.1 from it, and `SGDiam.st` proves it for every `k ≥ 1`.

**Theorem 1.1 for every `k ≥ 1`, through the drum model** (definitions and statements in `lean/SGDiam/DrumSpec.lean`
and `lean/SGDiam/IsoSpec.lean`):
- **Lemma 2.2**, with no named input: `SGDiam.lem22 : SGDiam.stmt_lem22`. For `h ≥ 2` the drum `D_h` is connected, and
  the distance of `(i,j)` and `(i',j')` is `min {|i − i'| + Δ, (i − 1) + (i' − 1) + β(Δ), (h − i) + (h − i') + β(Δ)}`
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

**Theorem 1.3** (statements in `lean/SGDiam/SpecR3.lean`), for every `k ≥ 1`, with no named input:
- **First part**: `SGDiam.R3.r3_bound : SGDiam.stmt_r3_bound`. Any two vertices of `SG(2k+3,k)` are at distance at
  most `⌊2k/3⌋ + 1`. This is stated with Mathlib's extended diameter `SimpleGraph.ediam`, which is infinite for a
  disconnected graph (the vertex set is nonempty here); `SGDiam.R3.diam_r3_le` is the same bound for
  `SimpleGraph.diam`.
- **Second part**: `SGDiam.R3.conj1_r2 : SGDiam.stmt_conj1_r2`. `D(SG(2k+3,k)) ≤ D(SG(2k+2,k))`.

**Theorem 1.2 and Conjecture 1 of Ledezma et al.** (statements in `lean/SGDiam/SpecMono.lean`), with no named input:
- **Theorem 1.2**: `SGDiam.Mono.thm12 : SGDiam.stmt_thm12`. For `k ≥ 1`, `r ≥ 2` and `k ≤ 3r + 4`,
  `D(SG(2k+r+1,k)) ≤ D(SG(2k+r,k))`.
- **The cases of Conjecture 1 that follow from Theorems 1.1, 1.2 and 1.3**:
  `SGDiam.Mono.conj1_cases : SGDiam.stmt_conj1_cases`. The same inequality for `k ≥ 1` and `r ≥ 1` with `r ≤ 2` or
  `k ≤ 3r + 4`, that is, for `1 ≤ r ≤ 2` and every `k`, and for every `r ≥ max {1, (k − 4)/3}`.
- **Section 1**: `SGDiam.Mono.r1 : SGDiam.stmt_r1`: for `k ≥ 1`, `D(SG(2k+1,k)) = k` and
  `D(SG(2k+1,k)) − D(SG(2k+2,k)) = ⌊k/4⌋`. `SGDiam.Mono.cycle : SGDiam.stmt_r1_cycle`: `SG(2k+1,k)` is the cycle
  `C_{2k+1}`. `SGDiam.Mono.compare : SGDiam.stmt_compare`: the value in equation (1) is one less than the one in
  Theorem 1.1 if `k ≡ 2 (mod 4)`, and equal to it otherwise.
- **Connectivity**: `SGDiam.Mono.connected : SGDiam.stmt_connected`. `SG(n,k)` is connected for `n ≥ 2k ≥ 2`.

**Proposition 4.1** (statement in `lean/SGDiam/SpecLower.lean`), with no named input:
`SGDiam.Mono.prop41 : SGDiam.stmt_prop41`. `D(SG(2k+r,k)) ≥ ⌈(k − 1)/r⌉ + 1` for `k ≥ 2` and `r ≥ 1`.

**Theorem 4.3** (statements in `lean/SGDiam/SpecUpper.lean`), with no named input:
- **The bound**: `SGDiam.Mono.upper : SGDiam.stmt_upper`. `D(SG(2k+r,k)) ≤ ⌈k/⌊r/2⌋⌉ + 1` for `k ≥ 1` and `r ≥ 2`. It
  is stated with `SimpleGraph.ediam`, so it includes that the graph is connected.
- **Its consequences in Section 4**: `SGDiam.Mono.upper_cor : SGDiam.stmt_upper_cor`. `D < 2k/r + 2` for even `r`,
  `D < 2k/(r − 1) + 2` for odd `r`, and `D < 3k/r + 2` for every `r ≥ 2`, where `D = D(SG(2k+r,k))`. With Proposition
  4.1, `SGDiam.Mono.order : SGDiam.stmt_order`: `k/r ≤ D < 5k/r` for `2 ≤ r ≤ k`, so `D` has order `k/r` uniformly in
  this range.
- **Corollary 4.4**: `SGDiam.Mono.cor44 : SGDiam.stmt_cor44`. `D(SG(2k+r,k)) = 4` for `2⌈k/3⌉ ≤ r ≤ k − 3`. The note
  takes the lower bound from Corollary 4 of Ledezma et al.; here `SGDiam.Mono.four_le_ediam_of_le` proves
  `D(SG(2k+r,k)) ≥ 4` for `1 ≤ r ≤ k − 3` directly.
- **A remark at the end of Section 7**: `SGDiam.Mono.not_three : SGDiam.stmt_not_three`. For `r = 6` and for every
  `r ≥ 8`, `D(SG(2k+r,k))` is not `3k/(r + 2) + O(1)`.

**The finite claims** (statements in `lean/SGDiam/Spec.lean`), all with no named input:
- **Theorem 1.1 for `1 ≤ k ≤ 12`**: `SGDiam.small : SGDiam.stmt_small`. `D(SG(2k+2,k)) = ⌈3k/4⌉`.
- **Equation (1) fails at `k = 6`**: `SGDiam.C1 : SGDiam.stmt_C1`. The vertices `{1,3,5,7,9,12}` and `{2,4,7,9,11,14}`
  of `SG(14,6)` (named in the note) are at distance 5, and `D(SG(14,6)) = 5`, while (1) gives 4. Hence (1) is false as
  a statement for all `k ≥ 3`.
- **Equation (1) fails at `k = 10`**: `SGDiam.C1' : SGDiam.stmt_C1'`. The vertices `{1,3,5,7,9,11,13,15,18,20}` and
  `{1,3,5,7,10,12,14,16,18,21}` of `SG(22,10)` (found by computer search; the note does not list them) are at distance
  8, and `D(SG(22,10)) = 8`, while (1) gives 7.
- **Equation (2) is false; the first example of Corollary 7.1**: `SGDiam.C2 : SGDiam.stmt_C2`. `D(SG(22,10)) = 8` and
  `D(SG(23,10)) = 6`. Hence (2) is false as a statement for all `2 ≤ r ≤ k − 2`.
- **The second example of Corollary 7.1**: `SGDiam.C2' : SGDiam.stmt_C2'`. `D(SG(24,11)) = 9`, which is also the value
  given by (1), and `D(SG(25,11)) = 7`; so (2) fails at `(k, r) = (11, 2)`.
- **The first values in Table 1 for `r = 3`**: `SGDiam.r3 : SGDiam.stmt_r3`. `D(SG(2k+3,k)) = 5, 6, 6, 6, 7` for
  `k = 7, 8, 9, 10, 11`, consistent with Conjecture 7.2.

`#print axioms` for these theorems and for the main lemmas of Theorems 1.2, 1.3 and 4.3 (40 lines) reports at most
`[propext, Classical.choice, Quot.sound]` (`lean/AxiomsCheck/SGDiamAxioms.lean`).

## The drum model

The drum `D_h` has vertex set `Fin h × Fin (2h)`: its layers `0, …, h − 1` are the layers `1, …, h` of the note, and
its columns `Fin (2h)` represent `ℤ_{2h}`, with addition modulo `2h`. Its edges (`drumRel`) are those of
`P_h □ C_{2h}` and the pairs in the first or the last layer whose columns differ by an odd number. The involution
`γ(i,j) = (h + 1 − i, j + h)` of the note is `drumGam`, and the reduced drum `reducedDrum h` is the quotient by `γ`:
its vertices are the classes `{u, γ(u)}`, two classes being adjacent when some of their representatives are. The
right-hand side of Lemma 2.2 is `drumDist`; with layers starting at `0`, its term `(i − 1) + (i' − 1)` reads `i + i'`,
and its term `(h − i) + (h − i')` reads `(h − 1 − i) + (h − 1 − i')`.

Lemma 2.2 is proved by local checks in place of the note's analysis of a shortest path: the formula changes by at most
one along every edge, drops by one along some edge at every vertex other than the target, and vanishes only at the
target, and such a function is the distance to the target (`edist_eq_of_potential` in `lean/SGDiam/DrumDist.lean`).
The same argument on `D'_h`, for the function `[u] ↦ min {drumDist(u,v), drumDist(u,γ(v))}` of the class `[u]` (equal
to `min {d(u,v), d(u,γ(v))}` by Lemma 2.2), gives (3). `lean/SGDiam/Thm11.lean` proves the upper bound of Section 3 in
the form `4R ≤ 3h`, where `R` is the distance of two classes, so `R ≤ ⌊3h/4⌋ = ⌈3(h − 1)/4⌉`. It derives this from the
four inequalities `R ≤ X₁, …, R ≤ X₄` and the definition of `β` with one call of the decision procedure `omega`. That
call takes the place of the note's summation `X₁ + X₂ + X₃ + X₄ = 3h − 2 + β(Δ) + β(h − Δ)`, its case analysis on
`k mod 4` and the remark that `X₂ = X₃` is impossible for `0 < Δ < h`; the conditions on the triples `(a, t, Δ)` that
occur are not needed. The file then checks the four families of pairs in the table of Section 3 and transfers the
diameter along the isomorphism `STDrumIso k` (`diam_eq_of_iso`).

## The isomorphism

For the drum vertex `(i, j)` (layer `0 ≤ i ≤ k`, column `j < n = 2k + 2`), `stab k (i, j)`
(`lean/SGDiam/DrumIso.lean`) is the set of `x` whose offset `e = (x − j + i) mod n` is even with `2 ≤ e ≤ 2i` or odd
with `e ≥ 2i + 3`: the points of one parity on one arc of `C_n` and of the other parity on the complementary arc. It
is an independent `k`-set, it is the same for `u` and `γ(u)`, and it defines the map `Phi` from the vertices of
`D'_{k+1}` to those of `SG(2k+2,k)`.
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

## Theorem 1.3: three particles

`lean/SGDiam/R3/Model.lean` describes a vertex of `SG(2k+3,k)`, `n = 2k + 3`, by its three *particles* (Section 6),
also called its free edges here: the edges `{a, a + 1}` of the cycle that the vertex does not meet, each given by `a`.
They are listed as integers `a < b < c < a + n` with odd gaps (`IsP v a b c`). Every vertex has such a triple
(`exists_tri`), every such triple belongs to a vertex (`exists_isP`), and only to one (`IsP.unique`), and `a, b, c`
are the free edges of that vertex modulo `n` (`IsP.free`); this is Lemma 6.1. The steps of Lemma 6.2 are `adj_step`
(part (1)) and `adj_lump1`, `adj_lump3`, `adj_lump3'` (part (2)). After choosing integer lifts, each of these facts is
a statement of linear integer arithmetic, proved with `omega`. `lean/SGDiam/R3/Walk.lean` proves Lemmas 6.3, 6.4 and
6.5 (`express`, `merge`, `walk3`), and `lean/SGDiam/R3/Bound.lean` proves Lemma 6.6 (`exists_walk`) with the case
distinction of the note: `equal_gaps` when `n ≡ 2 (mod 3)` and all gaps are at least `⌊n/3⌋`, and `core` otherwise.

## Theorem 1.2: merging positions and counting

`lean/SGDiam/Mono/Lift.lean` proves Lemma 5.1 for the last position of the cycle (`liftV_adj`, `liftV_injective`; the
other positions follow by a rotation) and Lemma 5.2: two vertices of `SG(n+1,k)` that are mergeable at a common
position are at distance at most `max {2, D(SG(n,k))}` (`edist_le_of_merge`). For all other pairs it proves the
conditions (F), (J), (L) of Lemma 5.3 (`allBad_of_no_merge`); the converse is not needed.
`lean/SGDiam/Mono/Count.lean` and `lean/SGDiam/Mono/Near.lean` prove Lemma 5.4 (`near2`, `near3`, `near4`; vertices
without a common element are adjacent by definition). They replace the note's counting over blocks by comparing the
types of consecutive positions: there are as many steps from `U` to `E` as from `E` to `V` (`inc_eq`).

`lean/SGDiam/Mono/Lower.lean` proves the lower bounds that the proof of Theorem 1.2 takes from Proposition 4.1 by
counting. Let `r ≥ 1`, and let `u, v` be vertices of `SG(2k+r,k)` with `1 ≤ s < k` common elements; they are not
adjacent. If `r + s < k`, they have no common neighbour, since the complement of `u ∪ v` has only `r + s` elements. If
`s > r`, there is no walk of length 3, since its two inner vertices would be disjoint and avoid `u ∩ v`. So
`D(SG(2k+r,k)) ≥ 3` for `r ≤ k − 2` (`s = 1`) and `D(SG(2k+r,k)) ≥ 4` for `k ≥ 2r + 2` (`s = r + 1`).

`lean/SGDiam/Mono/Conn.lean` proves by induction on `n` that the extended diameter is finite for `n ≥ 2k ≥ 2`;
`connected` in `lean/SGDiam/Mono/Thm12.lean` is the resulting statement. `lean/SGDiam/Mono/R1.lean` treats
`SG(2k+1,k)`: the free edge of a vertex identifies the graph with the cycle `C_{2k+1}` (`r1_cycle`), and
`D(SG(2k+1,k)) = k`, which with Theorem 1.1 gives the case `r = 1` of Conjecture 1.

## Proposition 4.1

The note derives Proposition 4.1 from the diameter of the Kneser graph (Valencia-Pabon and Vera).
`lean/SGDiam/Mono/Prop41.lean` proves it directly. Along a walk that starts at `u`, two consecutive vertices `w, w'`
are disjoint, and only `r` elements lie outside `w ∪ w'`; so `k − r ≤ |u ∩ w| + |u ∩ w'| ≤ k` (`both_step`). Hence a
walk of length `2m` from `u` to `v` needs `k ≤ |u ∩ v| + m r`, and one of length `2m + 1` needs `|u ∩ v| ≤ m r`
(`walk_counts`). With `q = ⌈(k − 1)/r⌉`, two vertices with `⌊(q − 1)/2⌋ r + 1` common elements are at distance at
least `q + 1`.

## Theorem 4.3: parity classes

`lean/SGDiam/Mono/Upper.lean` follows the note. The two classes are the even and the odd positions of `0, …, n − 1`,
`n = 2k + r`, and `m = ⌊r/2⌋`. `step` is Lemma 4.2: a vertex with `b` elements in one class has a neighbour with at
most `max {0, b − m}` elements in the other class. The count behind it is `cnt_nb_add`: if `B` is the set of the
elements of a vertex in one class, the number of positions with a neighbour in `B`, plus the number of those with both
neighbours in `B`, is `2|B|`. For odd `n` the positions `0` and `n − 1` are adjacent and both even, and `step` treats
the same cases as the note. Instead of choosing how many elements of each kind the neighbour has, `exists_nbr` takes
`k` elements of an independent set that avoids the given vertex, as many as possible in the first class.
`edist_le_of_class` makes `T = ⌈k/m⌉ − 1` steps in total from two given vertices, and `edist_le_two_of_few` finds a
common neighbour of the two vertices that are reached. `lean/SGDiam/Mono/Order.lean` derives `order` and `not_three`.

`lean/SGDiam/Mono/Four.lean` proves Corollary 4.4. For the lower bound it uses two vertices whose gaps (maximal sets
of consecutive positions outside the vertex) have at most two elements. A neighbour of such a vertex has exactly one
element in each of its `k` gaps, so it contains every gap with one element (`succ_mem_of_tight`). The first vertex
begins with `0, 2, 4, 6`, so its neighbours contain `1` and `5`; the second one begins with `0, 2, 5`, so its
neighbours contain `1` (`exists_tight1`, `exists_tight2`). Both contain `0`, and the second one contains `5`; this
excludes walks of length `1`, `2` and `3`.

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

- In Section 1: the results quoted from the literature (the diameters for `r ≥ k − 3`, the upper bound `k − r + 1` for
  `3 ≤ r ≤ k − 4`, the chromatic number, and that `SG(n,k)` is vertex-critical), and the finitely many cases of
  Conjecture 1 that the note decides by the computed values in Section 7.
- The properties of `γ` stated in Section 2 (an automorphism without fixed points; `u` and `γ(u)` never adjacent) are
  not stated as theorems; only `γ ∘ γ = id` is (`drumGam_drumGam`). The definition of `D'_h` used here does not depend
  on them.
- Remark 3.1: the discussion of the proof of Theorem 6 of Ledezma et al. and the computer checks reported there. Lemma
  2.2 and the computation of Section 3 are proved here for all `h ≥ 2`, and Theorem 1.1 for all `k ≥ 1`.
- In Section 4: the results on Kneser graphs quoted in the proof of Proposition 4.1 (not needed here).
- In Section 5: the converse direction of Lemma 5.3, and Remark 5.5. (Lemma 5.1 is stated for the last position of the
  cycle only.)
- In Section 6: the description of the vertices of Lemma 6.2 (2) as sets `Π_q ∖ {c}` (here they are given by their
  particles); in Lemma 6.4, the vertices between the two ends of the walk; and the computation reported at the end of
  the section (every walk of Lemma 6.5 for `k ≤ 30`).
- Conjecture 7.2, and the computations of Section 7 other than those above: the values in Table 1 for `r ≥ 3` and in
  Corollary 7.1 not listed above (in particular the examples `(27,12)`, `(28,12)` and `(39,18)`, `(40,18)` of
  Corollary 7.1), the check of the formula of Conjecture 7.2 for `31 ≤ k ≤ 45`, the value `D(SG(54,25)) = 12`, the
  comparison of the values for `r ≤ 4` with `3k/(r + 2)`, and of those for `r = 4` with `⌈k/2⌉` and with the bound of
  Theorem 4.3, and the consistency of Table 1 with Conjecture 1 of Ledezma et al. (The row `r = 2` of Table 1 lists
  `⌈3k/4⌉` for `6 ≤ k ≤ 22` and is covered by `thm11_all`.)

## Contents

- `lean/SGDiam/` and `lean/SGDiam.lean`: the formalization; `Spec`, `Gen`, `BFS`, `Rot`, `Check`, `Small`, `Big` and
  `Main` for the finite claims; `DrumSpec`, `DrumDist`, `Thm11`, `IsoSpec` and `DrumIso` for Theorem 1.1 through the
  drum model; `SpecR3` and `R3/` for Theorem 1.3; `SpecMono`, `SpecLower`, `SpecUpper` and `Mono/` for Theorem 1.2,
  Proposition 4.1, Theorem 4.3, Corollary 4.4 and Section 1.
- `lean/SGCrit/Spec.lean` and `lean/SGCrit/Basic.lean`: reproduced unchanged from the Lean formalization of the note
  "Edges at regular vertices of Schrijver graphs are critical". This package uses only `SG`, `SGVert`, `CycIndep`,
  `cycSucc`, its inverse `cycPred`, the rotations `rot`, `rotSet` and lemmas about them. The other definitions and
  statements there belong to that formalization and are not used here; the module `SGCrit.Main` mentioned there is not
  included.
- `lean/AxiomsCheck/SGDiamAxioms.lean`: the axiom check.

## Building

Lean `v4.35.0` (`lean/lean-toolchain`) and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. The recorded
build did not use `lake`: it compiled each file directly with `lean`, in the dependency order of
`lean/BUILD_ORDER.txt`, against a prebuilt Mathlib at that commit, with no errors and no warnings (compiler output in
`build_final/`). The kernel checks take about 3 minutes in total, most of it for the five graphs `SG(2k+3,k)`,
`7 ≤ k ≤ 11` (204 to 650 vertices), with a peak memory of about 8.5 GiB. Elaborating `DrumIso` takes about
4 minutes and `DrumDist` about 2 minutes (mostly `omega`); the per-file compile times add up to about
12 minutes. Six declarations of version 1 (five in `lean/SGDiam/Big.lean`, one in `lean/SGDiam/DrumIso.lean`) raise
the elaboration limit with `set_option maxHeartbeats`; no other `set_option` occurs. `lean/lakefile.toml` is provided
for convenience (`lake exe cache get && lake build`).

## Review

The statements and proofs were reviewed by independent auditors that did not write the code: the finite claims in
`audits/AUDIT_1.md` (response `audits/AUDIT_1_RESPONSE.md`), the modules `DrumSpec`, `DrumDist` and `Thm11` with the
README in `audits/AUDIT_2.md` (response `audits/AUDIT_2_RESPONSE.md`), and the modules `IsoSpec` and `DrumIso`, the
docstrings changed with them, and the README of version 1 in `audits/AUDIT_3.md` (response
`audits/AUDIT_3_RESPONSE.md`). The modules added in version 2 were reviewed in `audits/AUDIT_4.md` (Theorems 1.2 and
1.3, the diameter of `SG(2k+1,k)` and connectivity; response `audits/AUDIT_4_RESPONSE.md`) and, by the same auditor,
in `audits/AUDIT_5.md` (Proposition 4.1, the cycle `SG(2k+1,k)`, the comparison with equation (1), and additions for
the model of three particles and for Lemma 5.1; response `audits/AUDIT_5_RESPONSE.md`). These two reports and
`audits/AUDIT_6.md` use the numbers of an earlier text of version 2 of the note: Lemma 4.2 there is now Lemma 6.1, the
paragraph after Lemma 4.4 and Lemma 4.5 there are now Lemma 6.2, Lemmas 6.1 to 6.4 there are now Lemmas 6.3 to 6.6,
and Lemmas 4.3 and 4.6, Proposition 4.7 and Theorem 4.8 there were dropped. A second auditor reviewed Theorem 4.3, on
paper and in Lean: `audits/AUDIT_6.md` reviews a first form with the bound `2⌈⌊k/2⌋/⌊r/2⌋⌉ + 2` (response
`audits/AUDIT_6_RESPONSE.md`), and `audits/AUDIT_7.md` the final form, its consequences, the numbers used in the
documentation strings, and this README (response `audits/AUDIT_7_RESPONSE.md`). `audits/AUDIT_8.md` checks the
corrections made after that report and Corollary 4.4, whose lower bound was proposed in it (response
`audits/AUDIT_8_RESPONSE.md`). In the published copies of all reports, internal paths, folder and machine names, and
passages about local working conditions were replaced by neutral descriptions or shortened; the findings and verdicts
were not changed.

## Acknowledgement

Generative AI tools were used to write code, run analyses and draft text; the author directed the work and takes full
responsibility for its content. The audit reports in `audits/` are independent readings of the Lean sources against
the note by AI agents that did not write the code.
