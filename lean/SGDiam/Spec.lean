import SGCrit.Spec
import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Diameters of Schrijver graphs: finite claims (statements)

Finite claims of the note "Diameters of Schrijver graphs". Two of them concern Theorem 6 and
Conjecture 2 of A. V. Ledezma, A. Pastine, P. Torres and M. Valencia-Pabon, "On the diameter of Schrijver graphs",
arXiv:2112.01884v2 (journal version: Discrete Applied Mathematics 350 (2024) 15–30, where Theorem 6 is numbered
Theorem 5); they are equations (1) and (2) of the note. The names `PublishedTheorem6` and `PublishedConjecture2` follow
the arXiv numbering. The proofs are in `SGDiam.Main`.

Schrijver graphs are those of `SGCrit.Spec`: the vertices of `SG(n,k)` are the independent `k`-subsets of the cycle
`C_n` on `Fin n = {0, …, n-1}`, and two vertices are adjacent when they are disjoint. The note represents `[n]` by
`1, …, n`; here every element is shifted down by one. Distances and diameters are Mathlib's `SimpleGraph.dist` and
`SimpleGraph.diam`; `D(G)` denotes the diameter of `G`. Mathlib's `dist` and `diam` are `0` for unreachable pairs and
disconnected graphs; every value asserted here is positive, so it also certifies reachability (connectivity) and is
the usual distance (diameter).

`SGCrit/Spec.lean` and `SGCrit/Basic.lean` are verbatim copies from the Lean formalization of the note "Edges at
regular vertices of Schrijver graphs are critical". Only `SG`, `SGVert`, `CycIndep`, `cycSucc`, its inverse
`cycPred`, the rotations `rot`, `rotSet` and lemmas about them are used here; the other declarations of
`SGCrit.Spec` are statements proved only in that formalization (its module `SGCrit.Main` is not part of this
package).

Theorem 1.1 of the note for every `k ≥ 1` is `SGDiam.thm11_all` (statement `stmt_thm11_all` in `SGDiam.IsoSpec`), with
no named input; Theorem 2.1 of the note, the drum isomorphism of Simonyi and Tardos, is `SGDiam.st`. Theorems 1.2, 1.3
and 4.3, Proposition 4.1, Corollary 4.4, and the statements of Section 1 on `SG(2k+1,k)` and on equation (1) are stated
in `SGDiam.SpecMono`, `SGDiam.SpecR3`, `SGDiam.SpecUpper` and `SGDiam.SpecLower`. Not formalized: the results that
Section 1 quotes from the literature and the finitely many cases of Conjecture 1 that it decides by computed values; the
properties of `γ` stated in Section 2 other than `γ ∘ γ = id`; Remark 3.1; the results on Kneser graphs quoted in the
proof of Proposition 4.1 (not needed here); in Section 5, the converse direction of Lemma 5.3 and Remark 5.5; in Section
6, the description of vertices by the sets `Π_q` and the computation reported at the end; Conjecture 7.2; and the
comparisons and computations of Section 7 other than those stated in this package (the row `r = 2` of Table 1 follows
from `SGDiam.thm11_all`).
-/

namespace SGDiam

open SGCrit

/-- The value in equation (1) of the note: `⌊3k/4⌋ + (k mod 2)`. -/
def publishedFormula (k : ℕ) : ℕ := 3 * k / 4 + k % 2

/-- Equation (1) of the note (Theorem 6 of arXiv:2112.01884v2, Theorem 5 of the journal version):
`D(SG(2k+2,k)) = ⌊3k/4⌋ + (k mod 2)` for every `k ≥ 3`. -/
def PublishedTheorem6 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (SG (2 * k + 2) k).diam = publishedFormula k

/-- Equation (2) of the note (Conjecture 2 of arXiv:2112.01884v2):
`D(SG(2k+r,k)) - D(SG(2k+r+1,k)) ∈ {0, 1}` for `2 ≤ r ≤ k - 2`. -/
def PublishedConjecture2 : Prop :=
  ∀ k r : ℕ, 2 ≤ r → r + 2 ≤ k →
    (SG (2 * k + r + 1) k).diam ≤ (SG (2 * k + r) k).diam ∧
      (SG (2 * k + r) k).diam ≤ (SG (2 * k + r + 1) k).diam + 1

/-- The value in Theorem 1.1 of the note: `⌈3k/4⌉`. -/
def noteFormula (k : ℕ) : ℕ := (3 * k + 3) / 4

/-- The vertex `{1,3,5,7,9,12}` of `SG(14,6)` named in the note (here `{0,2,4,6,8,11}`). -/
def u14 : SGVert 14 6 := ⟨{0, 2, 4, 6, 8, 11}, by decide, by unfold CycIndep; decide⟩

/-- The vertex `{2,4,7,9,11,14}` of `SG(14,6)` named in the note (here `{1,3,6,8,10,13}`). -/
def w14 : SGVert 14 6 := ⟨{1, 3, 6, 8, 10, 13}, by decide, by unfold CycIndep; decide⟩

/-- The vertex `{1,3,5,7,9,11,13,15,18,20}` of `SG(22,10)` (here shifted down by one), found by computer search; the
note does not list it. -/
def u22 : SGVert 22 10 := ⟨{0, 2, 4, 6, 8, 10, 12, 14, 17, 19}, by decide, by unfold CycIndep; decide⟩

/-- The vertex `{1,3,5,7,10,12,14,16,18,21}` of `SG(22,10)` (here shifted down by one), found by computer search; the
note does not list it. -/
def w22 : SGVert 22 10 := ⟨{0, 2, 4, 6, 9, 11, 13, 15, 17, 20}, by decide, by unfold CycIndep; decide⟩

/-- (C1) Equation (1) fails at `k = 6`: the vertices `u14`, `w14` of `SG(14,6)` are at distance `5`, and
`D(SG(14,6)) = 5`, while (1) gives `4`. -/
def stmt_C1 : Prop :=
  (SG 14 6).dist u14 w14 = 5 ∧ (SG 14 6).diam = 5 ∧ publishedFormula 6 = 4 ∧ ¬ PublishedTheorem6

/-- (C1') Equation (1) fails at `k = 10` too: the vertices `u22`, `w22` of `SG(22,10)` (not listed in the note) are
at distance `8`, and `D(SG(22,10)) = 8`, while (1) gives `7`. -/
def stmt_C1' : Prop :=
  (SG 22 10).dist u22 w22 = 8 ∧ (SG 22 10).diam = 8 ∧ publishedFormula 10 = 7

/-- (C2) Equation (2) is false; the first example of Corollary 7.1 of the note (`k = 10`, `r = 2`):
`D(SG(22,10)) = 8` and `D(SG(23,10)) = 6`. -/
def stmt_C2 : Prop :=
  (SG 22 10).diam = 8 ∧ (SG 23 10).diam = 6 ∧ ¬ PublishedConjecture2

/-- (C2') The second example of Corollary 7.1 of the note (`k = 11`, `r = 2`): `D(SG(24,11)) = 9` and
`D(SG(25,11)) = 7`, so (2) fails at `(k, r) = (11, 2)` since `9 > 7 + 1`; here (1) gives the correct value
`⌊33/4⌋ + 1 = 9`. -/
def stmt_C2' : Prop :=
  (SG 24 11).diam = 9 ∧ publishedFormula 11 = 9 ∧ (SG 25 11).diam = 7

/-- The first values in Table 1 of the note for `r = 3` (`k = 7, …, 11`), consistent with Conjecture 7.2 of the
note: `D(SG(17,7)) = 5`, `D(SG(19,8)) = 6`, `D(SG(21,9)) = 6`, `D(SG(23,10)) = 6`, `D(SG(25,11)) = 7`. -/
def stmt_r3 : Prop :=
  (SG 17 7).diam = 5 ∧ (SG 19 8).diam = 6 ∧ (SG 21 9).diam = 6 ∧ (SG 23 10).diam = 6 ∧ (SG 25 11).diam = 7

/-- Theorem 1.1 of the note for `1 ≤ k ≤ 12`: `D(SG(2k+2,k)) = ⌈3k/4⌉`. -/
def stmt_small : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 12 → (SG (2 * k + 2) k).diam = noteFormula k

end SGDiam
