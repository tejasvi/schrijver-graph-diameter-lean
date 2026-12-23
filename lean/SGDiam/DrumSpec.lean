import SGDiam.Spec

/-!
# Theorem 1.1 of the note for every `k ≥ 1`, from the drum model (statements)

Section 2 of the note describes `SG(2k+2,k)` by the drum model of Simonyi and Tardos: by Theorem 4 of G. Simonyi and
G. Tardos, "On 4-chromatic Schrijver graphs: their structure, non-3-colorability, and critical edges", Acta Math.
Hungar. 161 (2020), no. 2, 583–617 (numbering of arXiv:1912.03724v1), `SG(2k+2,k)` is isomorphic to the reduced drum
`D'_{k+1}` (Theorem 2.1 of the note). This isomorphism is the `Prop`-valued definition `STDrumIso k`; `SGDiam.thm11`
derives Theorem 1.1 from it, and `SGDiam.DrumIso` proves it for every `k ≥ 1` (`SGDiam.st`), which gives Theorem 1.1
for every `k ≥ 1` with no named input (`SGDiam.thm11_all`; statements in `SGDiam.IsoSpec`). The other steps of the
proof of Theorem 1.1 are Lemma 2.2 (`stmt_lem22`), the distance formula (3) in `D'_h` (`stmt_quot`) and the
computation of Section 3, `D(D'_h) = ⌈3(h-1)/4⌉` (`stmt_reducedDiam`). For `1 ≤ k ≤ 12`, Theorem 1.1 is also proved
by computation (`stmt_small` in `SGDiam.Spec`).

**Encoding.** For `h ≥ 2` and `m = 2h`, the note's drum `D_h` has vertex set `[h] × ℤ_m`. Here the vertex set is
`Fin h × Fin (2 * h)`: the layers `1, …, h` of the note are `0, …, h - 1`, and `ℤ_m` is `Fin m` with addition modulo
`m`. The edges are the pairs `(i,j)(i,j+1)` and `(i,j)(i+1,j)` of `P_h □ C_m` and the pairs `(i,j)(i,j')` with `i` the
first or the last layer and `j - j'` odd (`drumRel`, made symmetric by `SimpleGraph.fromRel`). The involution
`γ(i,j) = (h+1-i, j+h)` is `drumGam`; on the layers `0, …, h - 1` it is `i ↦ h - 1 - i` (`Fin.rev`). The reduced drum
`D'_h` (`reducedDrum`) has as vertices the classes `{u, γ(u)}` (the quotient by `drumSetoid`), two classes being
adjacent when some of their representatives are adjacent in `D_h`. Distances and diameters are Mathlib's
`SimpleGraph.dist` and `SimpleGraph.diam`, as in `SGDiam.Spec`. `stmt_lem22` and `stmt_quot` also assert
connectivity, and the diameters asserted in `stmt_reducedDiam` and `stmt_thm11` are positive, which implies
connectivity; so these are the usual distances and diameters.
-/

namespace SGDiam

open SGCrit

/-- The edges of the drum `D_h`, one orientation of each: `(i,j)(i,j+1)` and `(i,j)(i+1,j)` of `P_h □ C_{2h}`, and
`(i,j)(i,j')` with `i` the first or the last layer and `j - j'` odd. Layers are `0, …, h - 1` (the note's `1, …, h`),
columns are `Fin (2h)`, and `j + 1` is taken modulo `2h`. -/
def drumRel (h : ℕ) (u v : Fin h × Fin (2 * h)) : Prop :=
  (u.1 = v.1 ∧ (u.2.val + 1) % (2 * h) = v.2.val) ∨
    (u.2 = v.2 ∧ u.1.val + 1 = v.1.val) ∨
    (u.1 = v.1 ∧ (u.1.val = 0 ∨ u.1.val + 1 = h) ∧ (u.2.val + v.2.val) % 2 = 1)

/-- The drum `D_h` of Section 2 of the note. -/
def drum (h : ℕ) : SimpleGraph (Fin h × Fin (2 * h)) :=
  SimpleGraph.fromRel (drumRel h)

/-- The involution `γ(i,j) = (h+1-i, j+h)` of the note, with layers `0, …, h - 1`: `(i,j) ↦ (h-1-i, j+h mod 2h)`. -/
def drumGam (h : ℕ) (u : Fin h × Fin (2 * h)) : Fin h × Fin (2 * h) :=
  (u.1.rev, ⟨(u.2.val + h) % (2 * h), Nat.mod_lt _ (by have := u.2.isLt; omega)⟩)

theorem colShift_lt {h j : ℕ} (hj : j < h) : (j + h) % (2 * h) = j + h :=
  Nat.mod_eq_of_lt (by omega)

theorem colShift_ge {h j : ℕ} (h1 : h ≤ j) (h2 : j < 2 * h) : (j + h) % (2 * h) = j - h := by
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- `γ` is an involution. -/
theorem drumGam_drumGam (h : ℕ) (u : Fin h × Fin (2 * h)) : drumGam h (drumGam h u) = u := by
  obtain ⟨i, j⟩ := u
  have hj := j.isLt
  refine Prod.ext (Fin.rev_rev i) (Fin.ext ?_)
  show ((j.val + h) % (2 * h) + h) % (2 * h) = j.val
  rcases Nat.lt_or_ge j.val h with hjh | hjh
  · rw [colShift_lt hjh, colShift_ge (by omega) (by omega)]
    omega
  · rw [colShift_ge hjh hj, colShift_lt (by omega)]
    omega

/-- The relation `v = u ∨ v = γ(u)`; its classes are the pairs `{u, γ(u)}`. -/
def drumSetoid (h : ℕ) : Setoid (Fin h × Fin (2 * h)) where
  r u v := v = u ∨ v = drumGam h u
  iseqv := by
    refine ⟨fun u => Or.inl rfl, fun {u v} huv => ?_, fun {u v w} huv hvw => ?_⟩
    · rcases huv with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (drumGam_drumGam h u).symm
    · rcases huv with rfl | rfl <;> rcases hvw with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (drumGam_drumGam h u)

/-- The reduced drum `D'_h` of the note: the quotient of `D_h` by `γ`. Its vertices are the classes `{u, γ(u)}`, and two
classes are adjacent when some of their representatives are adjacent in `D_h` (`SimpleGraph.fromRel` also requires the
two classes to be distinct). -/
def reducedDrum (h : ℕ) : SimpleGraph (Quotient (drumSetoid h)) :=
  SimpleGraph.fromRel fun p q =>
    ∃ u v, Quotient.mk (drumSetoid h) u = p ∧ Quotient.mk (drumSetoid h) v = q ∧ (drum h).Adj u v

/-- `Δ(j,j') = min(|j - j'|, 2h - |j - j'|)`, the distance of the columns `j, j' < 2h` in the cycle `C_{2h}`. -/
def colDist (h j j' : ℕ) : ℕ :=
  min (max j j' - min j j') (2 * h - (max j j' - min j j'))

/-- `β(0) = 0`, `β(x) = 1` for odd `x`, and `β(x) = 2` for even `x > 0`. -/
def beta (x : ℕ) : ℕ :=
  if x = 0 then 0 else if x % 2 = 1 then 1 else 2

/-- The right-hand side of Lemma 2.2 of the note for `u = (i,j)` and `v = (i',j')`, with layers `0, …, h - 1` (the
note's `i - 1` and `i' - 1`) and `Δ = Δ(j,j')`: `min {|i - i'| + Δ, i + i' + β(Δ), (h-1-i) + (h-1-i') + β(Δ)}`. -/
def drumFormula (h i j i' j' : ℕ) : ℕ :=
  min (max i i' - min i i' + colDist h j j')
    (min (i + i' + beta (colDist h j j')) ((h - 1 - i) + (h - 1 - i') + beta (colDist h j j')))

/-- `drumFormula` for two vertices of `D_h`. -/
def drumDist (h : ℕ) (u v : Fin h × Fin (2 * h)) : ℕ :=
  drumFormula h u.1.val u.2.val v.1.val v.2.val

/-- **Lemma 2.2 of the note**: for `h ≥ 2`, `D_h` is connected and `d_{D_h}(u,v)` is given by `drumDist`. -/
def stmt_lem22 : Prop :=
  ∀ h : ℕ, 2 ≤ h → (drum h).Connected ∧ ∀ u v, (drum h).dist u v = drumDist h u v

/-- **Equation (3) of the note**: for `h ≥ 2`, `D'_h` is connected, and the distance of the classes of `u` and `v` is
`min {d_{D_h}(u,v), d_{D_h}(u,γ(v))}`. -/
def stmt_quot : Prop :=
  ∀ h : ℕ, 2 ≤ h → (reducedDrum h).Connected ∧
    ∀ u v, (reducedDrum h).dist (Quotient.mk (drumSetoid h) u) (Quotient.mk (drumSetoid h) v) =
      min ((drum h).dist u v) ((drum h).dist u (drumGam h v))

/-- **Section 3 of the note** (the computation in the proof of Theorem 1.1): for `h ≥ 2`, the diameter of `D'_h` is
`⌈3(h-1)/4⌉`. -/
def stmt_reducedDiam : Prop :=
  ∀ h : ℕ, 2 ≤ h → (reducedDrum h).diam = noteFormula (h - 1)

/-- Theorem 2.1 of the note (Simonyi and Tardos, Theorem 4 of arXiv:1912.03724v1) for `k`: `SG(2k+2,k)` is
isomorphic to the reduced drum `D'_{k+1}`. Proved for every `k ≥ 1` in `SGDiam.DrumIso` (`SGDiam.st`). -/
def STDrumIso (k : ℕ) : Prop :=
  Nonempty (SG (2 * k + 2) k ≃g reducedDrum (k + 1))

/-- **Theorem 1.1 of the note for every `k ≥ 1`**, from `STDrumIso k`: `D(SG(2k+2,k)) = ⌈3k/4⌉`. With `SGDiam.st` this
gives `stmt_thm11_all` in `SGDiam.IsoSpec`. -/
def stmt_thm11 : Prop :=
  ∀ k : ℕ, 1 ≤ k → STDrumIso k → (SG (2 * k + 2) k).diam = noteFormula k

end SGDiam
