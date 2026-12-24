import SGCrit.Basic
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The vertices of `SG(2k+3,k)` as three free edges

Section 6 of the note describes a vertex `v` of `SG(2k+3,k)` by its three *particles*: the elements `a` of the cycle
with `a, a + 1 ∉ v` (Lemma 6.1). We also call them the *free edges* of `v`, since `v` does not meet the edge
`{a, a + 1}`. Let `n = 2k + 3`.

* `Tri k a b c`: `a < b < c < a + n` are integers with `b - a` and `c - b` odd (then `a + n - c` is odd too). They stand
  for the particles `a, b, c` modulo `n`, in cyclic order.
* `IsP v a b c`: `v` is the vertex with particles `a, b, c`: between two consecutive particles `u < u'` its elements are
  `u + 2, u + 4, …, u' - 1`.
* `IsP.free`: the free edges of `v` are then `a, b, c` modulo `n`.
* `exists_isP`, `exists_tri`, `IsP.unique`: every such triple belongs to exactly one vertex, and every vertex has such a
  triple (Lemma 6.1). `IsP.rot`, `IsP.shift`: the same vertex with the particles listed from the next one,
  or moved by a multiple of `n`.
* `adj_step`: moving every particle by `±1` gives a neighbour (if the result is again a triple in this order, that is,
  if no two particles at distance `1` move towards each other); this is Lemma 6.2 (1).
* `adj_lump1`, `adj_lump3`, `adj_lump3'`: the steps between vertices in which two of the particles are at distance `1`
  (Lemma 6.2 (2)).
-/

namespace SGDiam.R3

open SGCrit

/-! ### Residues modulo `n = 2k + 3` -/

theorem dvd_cases {m x : ℤ} (hm : 0 < m) (h : m ∣ x) (h1 : -(2 * m) < x) (h2 : x < 2 * m) :
    x = -m ∨ x = 0 ∨ x = m := by
  obtain ⟨t, rfl⟩ := h
  have h3 : -2 < t := by nlinarith
  have h4 : t < 2 := by nlinarith
  have h5 : t = -1 ∨ t = 0 ∨ t = 1 := by omega
  rcases h5 with rfl | rfl | rfl
  · left
    ring
  · right
    left
    ring
  · right
    right
    ring

theorem eq_zero_of_dvd {m x : ℤ} (hm : 0 < m) (h : m ∣ x) (h1 : -m < x) (h2 : x < m) : x = 0 := by
  rcases dvd_cases hm h (by omega) (by omega) with h | h | h <;> omega

theorem dvd_diff {m w w' i : ℤ} (h : m ∣ w - i) (h' : m ∣ w' - i) : m ∣ w - w' := by
  have := dvd_sub h h'
  rwa [show w - i - (w' - i) = w - w' by ring] at this

theorem fin_eq_of_dvd {k : ℕ} {i j : Fin (2 * k + 3)}
    (h : (2 * (k : ℤ) + 3) ∣ ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) : i = j := by
  have hi := i.isLt
  have hj := j.isLt
  have := eq_zero_of_dvd (by omega) h (by omega) (by omega)
  exact Fin.ext (by omega)

/-- The residue of `z` modulo `n = 2k + 3`, as an element of the cycle. -/
def res (k : ℕ) (z : ℤ) : Fin (2 * k + 3) :=
  ⟨(z % (2 * (k : ℤ) + 3)).toNat, by
    have h1 := Int.emod_nonneg z (b := 2 * (k : ℤ) + 3) (by omega)
    have h2 := Int.emod_lt_of_pos z (b := 2 * (k : ℤ) + 3) (by omega)
    omega⟩

theorem res_dvd (k : ℕ) (z : ℤ) : (2 * (k : ℤ) + 3) ∣ z - (((res k z : Fin (2 * k + 3)) : ℕ) : ℤ) := by
  have h1 := Int.emod_nonneg z (b := 2 * (k : ℤ) + 3) (by omega)
  have h : (((res k z : Fin (2 * k + 3)) : ℕ) : ℤ) = z % (2 * (k : ℤ) + 3) := Int.toNat_of_nonneg h1
  rw [h]
  exact Int.dvd_self_sub_emod

theorem res_eq {k : ℕ} {z : ℤ} {i : Fin (2 * k + 3)} (h : (2 * (k : ℤ) + 3) ∣ z - ((i : ℕ) : ℤ)) : res k z = i := by
  apply fin_eq_of_dvd
  have := dvd_sub h (res_dvd k z)
  rwa [show z - ((i : ℕ) : ℤ) - (z - (((res k z : Fin (2 * k + 3)) : ℕ) : ℤ)) =
    (((res k z : Fin (2 * k + 3)) : ℕ) : ℤ) - ((i : ℕ) : ℤ) by ring] at this

/-- Every element of the cycle has a lift in the window `(a, a + n]`. -/
theorem exists_lift (k : ℕ) (a i : ℤ) :
    ∃ w, a < w ∧ w ≤ a + (2 * k + 3) ∧ (2 * (k : ℤ) + 3) ∣ w - i := by
  refine ⟨a + 1 + (i - a - 1) % (2 * (k : ℤ) + 3), ?_, ?_, ?_⟩
  · have := Int.emod_nonneg (i - a - 1) (b := 2 * (k : ℤ) + 3) (by omega)
    omega
  · have := Int.emod_lt_of_pos (i - a - 1) (b := 2 * (k : ℤ) + 3) (by omega)
    omega
  · have := dvd_neg.mpr (Int.dvd_self_sub_emod (x := i - a - 1) (m := 2 * (k : ℤ) + 3))
    rwa [show -(i - a - 1 - (i - a - 1) % (2 * (k : ℤ) + 3)) =
      a + 1 + (i - a - 1) % (2 * (k : ℤ) + 3) - i by ring] at this

/-- A multiple `D` of `n` that moves `x` into the window `(t - n, t]`. -/
theorem exists_shift (k : ℕ) (x t : ℤ) :
    ∃ D, (2 * (k : ℤ) + 3) ∣ D ∧ x + D ≤ t ∧ t < x + D + (2 * k + 3) := by
  obtain ⟨w, h1, h2, h3⟩ := exists_lift k (t - (2 * k + 3)) x
  exact ⟨w - x, h3, by omega, by omega⟩

theorem dvd_succ {k : ℕ} {i : Fin (2 * k + 3)} {w : ℤ} (h : (2 * (k : ℤ) + 3) ∣ w - ((i : ℕ) : ℤ)) :
    (2 * (k : ℤ) + 3) ∣ w + 1 - (((cycSucc i : Fin (2 * k + 3)) : ℕ) : ℤ) := by
  have hi := i.isLt
  by_cases h1 : i.val + 1 < 2 * k + 3
  · rw [cycSucc_val_of_lt h1]
    rwa [show w + 1 - ((i.val + 1 : ℕ) : ℤ) = w - ((i : ℕ) : ℤ) by omega]
  · rw [cycSucc_val_of_eq (by omega)]
    have := dvd_add h (dvd_refl (2 * (k : ℤ) + 3))
    rwa [show w - ((i : ℕ) : ℤ) + (2 * (k : ℤ) + 3) = w + 1 - ((0 : ℕ) : ℤ) by omega] at this

/-! ### The number of free edges -/

/-- An independent set `S` of the cycle `C_n` has `n - 2|S|` free edges, so exactly three if `n = 2|S| + 3`
(first statement of Lemma 6.1). -/
theorem card_free {n : ℕ} {S : Finset (Fin n)} (h : CycIndep S) :
    (Finset.univ.filter (fun i => i ∉ S ∧ cycSucc i ∉ S)).card + 2 * S.card = n := by
  have hP : (S.image cycPred).card = S.card := Finset.card_image_of_injective S cycPred_injective
  have hmem : ∀ i, i ∈ S.image cycPred ↔ cycSucc i ∈ S := by
    intro i
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rwa [cycSucc_cycPred]
    · intro hi
      exact ⟨cycSucc i, hi, cycPred_cycSucc i⟩
  have hd : Disjoint S (S.image cycPred) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    exact h i hi ((hmem i).mp hi')
  have hf : Finset.univ.filter (fun i => i ∉ S ∧ cycSucc i ∉ S) = (S ∪ S.image cycPred)ᶜ := by
    ext i
    rw [Finset.mem_filter, Finset.mem_compl, Finset.mem_union, hmem, not_or]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩
  have hc := Finset.card_add_card_compl (S ∪ S.image cycPred)
  rw [← hf, Finset.card_union_of_disjoint hd, hP, Fintype.card_fin] at hc
  omega

/-! ### Triples of particles -/

/-- `a < b < c < a + n`, `n = 2k + 3`, with `b - a` and `c - b` odd; then `a + n - c` is odd as well. -/
def Tri (k : ℕ) (a b c : ℤ) : Prop :=
  a < b ∧ b < c ∧ c < a + (2 * k + 3) ∧ (b - a) % 2 = 1 ∧ (c - b) % 2 = 1

/-- For `w` in the window `(a, a + n]`: `w` is one of `a + 2, a + 4, …, b - 1`, or `b + 2, b + 4, …, c - 1`, or
`c + 2, c + 4, …, a + n - 1`. -/
def Elt (a b c w : ℤ) : Prop :=
  (w ≤ b ∧ (w - a) % 2 = 0) ∨ (b < w ∧ w ≤ c ∧ (w - a) % 2 = 1) ∨ (c < w ∧ (w - a) % 2 = 0)

/-- `v` is the vertex of `SG(2k+3,k)` with particles `a, b, c`. -/
structure IsP {k : ℕ} (v : SGVert (2 * k + 3) k) (a b c : ℤ) : Prop where
  tri : Tri k a b c
  mem : ∀ (i : Fin (2 * k + 3)) (w : ℤ), a < w → w ≤ a + (2 * k + 3) →
    (2 * (k : ℤ) + 3) ∣ w - ((i : ℕ) : ℤ) → (i ∈ v.1 ↔ Elt a b c w)

theorem IsP.unique {k : ℕ} {u v : SGVert (2 * k + 3) k} {a b c : ℤ} (hu : IsP u a b c) (hv : IsP v a b c) :
    u = v := by
  apply Subtype.ext
  ext i
  obtain ⟨w, h1, h2, h3⟩ := exists_lift k a ((i : ℕ) : ℤ)
  rw [hu.mem i w h1 h2 h3, hv.mem i w h1 h2 h3]

theorem IsP.congr {k : ℕ} {v : SGVert (2 * k + 3) k} {a b c a' b' c' : ℤ} (h : IsP v a b c) (ha : a = a')
    (hb : b = b') (hc : c = c') : IsP v a' b' c' := by
  subst ha hb hc
  exact h

/-- The same vertex, with the particles listed from the second one. -/
theorem IsP.rot {k : ℕ} {v : SGVert (2 * k + 3) k} {a b c : ℤ} (h : IsP v a b c) :
    IsP v b c (a + (2 * k + 3)) := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, hm⟩ := h
  refine ⟨⟨h2, h3, by omega, h5, by omega⟩, fun i w hw1 hw2 hd => ?_⟩
  by_cases hw : w ≤ a + (2 * k + 3)
  · rw [hm i w (by omega) hw hd]
    unfold Elt
    omega
  · have hd' : (2 * (k : ℤ) + 3) ∣ w - (2 * k + 3) - ((i : ℕ) : ℤ) := by
      have := dvd_sub hd (dvd_refl (2 * (k : ℤ) + 3))
      rwa [show w - ((i : ℕ) : ℤ) - (2 * (k : ℤ) + 3) = w - (2 * k + 3) - ((i : ℕ) : ℤ) by ring] at this
    rw [hm i (w - (2 * k + 3)) (by omega) (by omega) hd']
    unfold Elt
    omega

/-- The same vertex, with the particles moved by a multiple of `n`. -/
theorem IsP.shift {k : ℕ} {v : SGVert (2 * k + 3) k} {a b c D : ℤ} (hD : (2 * (k : ℤ) + 3) ∣ D) (h : IsP v a b c) :
    IsP v (a + D) (b + D) (c + D) := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, hm⟩ := h
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, fun i w hw1 hw2 hd => ?_⟩
  have hd' : (2 * (k : ℤ) + 3) ∣ w - D - ((i : ℕ) : ℤ) := by
    have := dvd_sub hd hD
    rwa [show w - ((i : ℕ) : ℤ) - D = w - D - ((i : ℕ) : ℤ) by ring] at this
  rw [hm i (w - D) (by omega) (by omega) hd']
  unfold Elt
  omega

/-- If `a + n` is a lift of `i`, then `a + 1` is a lift of its successor. -/
theorem dvd_wrap {k : ℕ} {i : Fin (2 * k + 3)} {a : ℤ} (hd : (2 * (k : ℤ) + 3) ∣ a + (2 * k + 3) - ((i : ℕ) : ℤ)) :
    (2 * (k : ℤ) + 3) ∣ a + 1 - (((cycSucc i : Fin (2 * k + 3)) : ℕ) : ℤ) := by
  have := dvd_sub (dvd_succ hd) (dvd_refl (2 * (k : ℤ) + 3))
  rwa [show a + (2 * (k : ℤ) + 3) + 1 - (((cycSucc i : Fin (2 * k + 3)) : ℕ) : ℤ) - (2 * (k : ℤ) + 3) =
    a + 1 - (((cycSucc i : Fin (2 * k + 3)) : ℕ) : ℤ) by ring] at this

/-- The free edges of a set whose elements are described by `Elt a b c` are `a, b, c` modulo `n`. -/
theorem free_iff {k : ℕ} {a b c : ℤ} (htri : Tri k a b c) {S : Finset (Fin (2 * k + 3))}
    (hmem : ∀ (i : Fin (2 * k + 3)) (w : ℤ), a < w → w ≤ a + (2 * k + 3) →
      (2 * (k : ℤ) + 3) ∣ w - ((i : ℕ) : ℤ) → (i ∈ S ↔ Elt a b c w)) (i : Fin (2 * k + 3)) :
    (i ∉ S ∧ cycSucc i ∉ S) ↔ (i = res k a ∨ i = res k b ∨ i = res k c) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := htri
  obtain ⟨w, hw1, hw2, hd⟩ := exists_lift k a ((i : ℕ) : ℤ)
  have key : (i ∉ S ∧ cycSucc i ∉ S) ↔ (w = b ∨ w = c ∨ w = a + (2 * k + 3)) := by
    by_cases hw : w = a + (2 * k + 3)
    · subst hw
      rw [hmem i _ hw1 hw2 hd, hmem _ (a + 1) (by omega) (by omega) (dvd_wrap hd)]
      unfold Elt
      omega
    · rw [hmem i w hw1 hw2 hd, hmem _ (w + 1) (by omega) (by omega) (dvd_succ hd)]
      unfold Elt
      omega
  have hr : ∀ z : ℤ, i = res k z ↔ (2 * (k : ℤ) + 3) ∣ w - z := by
    intro z
    constructor
    · intro he
      have := dvd_diff hd (he ▸ res_dvd k z)
      exact this
    · intro hz
      refine (res_eq ?_).symm
      have := dvd_sub hd hz
      rwa [show w - ((i : ℕ) : ℤ) - (w - z) = z - ((i : ℕ) : ℤ) by ring] at this
  rw [key, hr, hr, hr]
  constructor
  · rintro (hw | hw | hw)
    · right
      left
      rw [hw, sub_self]
      exact dvd_zero _
    · right
      right
      rw [hw, sub_self]
      exact dvd_zero _
    · left
      rw [hw, show a + (2 * (k : ℤ) + 3) - a = 2 * (k : ℤ) + 3 by ring]
  · rintro (hw | hw | hw)
    · have := dvd_cases (by omega) hw (by omega) (by omega)
      omega
    · have := eq_zero_of_dvd (by omega) hw (by omega) (by omega)
      omega
    · have := eq_zero_of_dvd (by omega) hw (by omega) (by omega)
      omega

/-- **The particles are the free edges**: the free edges of the vertex with particles `a, b, c` are `a, b, c` modulo
`n`. -/
theorem IsP.free {k : ℕ} {v : SGVert (2 * k + 3) k} {a b c : ℤ} (h : IsP v a b c) (i : Fin (2 * k + 3)) :
    (i ∉ v.1 ∧ cycSucc i ∉ v.1) ↔ (i = res k a ∨ i = res k b ∨ i = res k c) :=
  free_iff h.tri h.mem i

/-- Every triple belongs to a vertex (the converse in Lemma 6.1). -/
theorem exists_isP {k : ℕ} {a b c : ℤ} (h : Tri k a b c) : ∃ v : SGVert (2 * k + 3) k, IsP v a b c := by
  classical
  have htri := h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin (2 * k + 3)), S = Finset.univ.filter
      (fun i : Fin (2 * k + 3) => ∃ w, a < w ∧ w ≤ a + (2 * k + 3) ∧ (2 * (k : ℤ) + 3) ∣ w - ((i : ℕ) : ℤ) ∧
        Elt a b c w) := ⟨_, rfl⟩
  have hmem : ∀ (i : Fin (2 * k + 3)) (w : ℤ), a < w → w ≤ a + (2 * k + 3) →
      (2 * (k : ℤ) + 3) ∣ w - ((i : ℕ) : ℤ) → (i ∈ S ↔ Elt a b c w) := by
    intro i w hw1 hw2 hd
    rw [hS, Finset.mem_filter]
    constructor
    · rintro ⟨-, w', hw1', hw2', hd', he⟩
      have h0 := eq_zero_of_dvd (by omega) (dvd_diff hd hd') (by omega) (by omega)
      rwa [show w = w' by omega]
    · intro he
      exact ⟨Finset.mem_univ i, w, hw1, hw2, hd, he⟩
  have hind : CycIndep S := by
    intro i hi hi'
    obtain ⟨w, hw1, hw2, hd⟩ := exists_lift k a ((i : ℕ) : ℤ)
    have e1 := (hmem i w hw1 hw2 hd).mp hi
    by_cases hw : w = a + (2 * k + 3)
    · subst hw
      have e2 := (hmem _ (a + 1) (by omega) (by omega) (dvd_wrap hd)).mp hi'
      unfold Elt at e1 e2
      omega
    · have e2 := (hmem _ (w + 1) (by omega) (by omega) (dvd_succ hd)).mp hi'
      unfold Elt at e1 e2
      omega
  have hne : ∀ x y : ℤ, a ≤ x → x < y → y < a + (2 * k + 3) → res k x ≠ res k y := by
    intro x y hx hxy hy he
    have hdx := res_dvd k x
    rw [he] at hdx
    have := eq_zero_of_dvd (by omega) (dvd_diff hdx (res_dvd k y)) (by omega) (by omega)
    omega
  have hfree : Finset.univ.filter (fun i => i ∉ S ∧ cycSucc i ∉ S) = {res k a, res k b, res k c} := by
    ext i
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, free_iff htri hmem]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩
  have h30 : (Finset.univ.filter (fun i => i ∉ S ∧ cycSucc i ∉ S)).card = 3 :=
    Finset.card_eq_three.mpr ⟨res k a, res k b, res k c, hne a b le_rfl h1 (by omega), hne a c le_rfl (by omega) h3,
      hne b c (by omega) h2 h3, hfree⟩
  have hc := card_free hind
  exact ⟨⟨S, by omega, hind⟩, ⟨htri, hmem⟩⟩

/-- If `X` alternates on `(u, u')` and fails at `u + 1`, then on `(u, u']` it holds exactly at `u + 2, u + 4, …`. -/
theorem run_parity {X : ℤ → Prop} {u u' : ℤ} (h0 : ¬ X (u + 1))
    (hs : ∀ z, u < z → z < u' → (X (z + 1) ↔ ¬ X z)) : ∀ z, u < z → z ≤ u' → (X z ↔ (z - u) % 2 = 0) := by
  have key : ∀ m : ℕ, u + 1 + (m : ℤ) ≤ u' → (X (u + 1 + (m : ℤ)) ↔ (m + 1) % 2 = 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [show u + 1 + ((0 : ℕ) : ℤ) = u + 1 by omega]
      exact ⟨fun h => absurd h h0, fun h => by omega⟩
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hs (u + 1 + (m : ℤ)) (by omega) (by omega)
      rw [show u + 1 + ((m + 1 : ℕ) : ℤ) = u + 1 + (m : ℤ) + 1 by omega, h2, h1]
      omega
  intro z h1 h2
  have h3 := key (z - u - 1).toNat (by omega)
  rw [show u + 1 + (((z - u - 1).toNat : ℕ) : ℤ) = z by omega] at h3
  rw [h3]
  omega

/-- Every vertex of `SG(2k+3,k)` has three particles in cyclic order at odd distances (Lemma 6.1). -/
theorem exists_tri {k : ℕ} (v : SGVert (2 * k + 3) k) : ∃ a b c, IsP v a b c := by
  classical
  obtain ⟨S, hcard, hind⟩ := v
  obtain ⟨F, hF⟩ : ∃ F, F = Finset.univ.filter (fun i => i ∉ S ∧ cycSucc i ∉ S) := ⟨_, rfl⟩
  have hF3 : F.card = 3 := by
    have := card_free hind
    rw [← hF] at this
    omega
  obtain ⟨e, he⟩ : ∃ e : Fin 3 ↪o Fin (2 * k + 3), Set.range e = (F : Set (Fin (2 * k + 3))) :=
    ⟨F.orderEmbOfFin hF3, Finset.range_orderEmbOfFin F hF3⟩
  have h01 : (e 0).val < (e 1).val := Fin.lt_def.mp (e.strictMono (by decide))
  have h12 : (e 1).val < (e 2).val := Fin.lt_def.mp (e.strictMono (by decide))
  have h2n := (e 2).isLt
  have h3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  have hfree : ∀ i : Fin (2 * k + 3), (i ∉ S ∧ cycSucc i ∉ S) ↔ (i = e 0 ∨ i = e 1 ∨ i = e 2) := by
    intro i
    have h1 : (i ∉ S ∧ cycSucc i ∉ S) ↔ i ∈ Set.range e := by
      rw [he, Finset.mem_coe, hF, Finset.mem_filter]
      exact ⟨fun h => ⟨Finset.mem_univ i, h⟩, fun h => h.2⟩
    rw [h1, Set.mem_range]
    constructor
    · rintro ⟨j, rfl⟩
      rcases h3 j with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (h | h | h)
      · exact ⟨0, h.symm⟩
      · exact ⟨1, h.symm⟩
      · exact ⟨2, h.symm⟩
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = (((e 0 : Fin (2 * k + 3)) : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = (((e 1 : Fin (2 * k + 3)) : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = (((e 2 : Fin (2 * k + 3)) : ℕ) : ℤ) := ⟨_, rfl⟩
  have hra : res k a = e 0 := res_eq (by rw [ha, sub_self]; exact dvd_zero _)
  have hrb : res k b = e 1 := res_eq (by rw [hb, sub_self]; exact dvd_zero _)
  have hrc : res k c = e 2 := res_eq (by rw [hc, sub_self]; exact dvd_zero _)
  have hsucc : ∀ z : ℤ, res k (z + 1) = cycSucc (res k z) := fun z => res_eq (dvd_succ (res_dvd k z))
  have hper : res k (a + (2 * k + 3)) = res k a := by
    apply res_eq
    have := dvd_add (res_dvd k a) (dvd_refl (2 * (k : ℤ) + 3))
    rwa [show a - (((res k a : Fin (2 * k + 3)) : ℕ) : ℤ) + (2 * (k : ℤ) + 3) =
      a + (2 * k + 3) - (((res k a : Fin (2 * k + 3)) : ℕ) : ℤ) by ring] at this
  have hz : ∀ z : ℤ, res k z = e 0 ∨ res k z = e 1 ∨ res k z = e 2 → res k z ∉ S ∧ res k (z + 1) ∉ S := by
    intro z h
    rw [hsucc]
    exact (hfree _).mpr h
  have hstep : ∀ z : ℤ, a < z → z < a + (2 * k + 3) → z ≠ b → z ≠ c → (res k (z + 1) ∈ S ↔ ¬ res k z ∈ S) := by
    intro z h1 h2 h3 h4
    have hnf : ¬ (res k z ∉ S ∧ cycSucc (res k z) ∉ S) := by
      rw [hfree]
      rintro (h | h | h)
      · have := eq_zero_of_dvd (by omega) (dvd_diff (h ▸ res_dvd k z) (hra ▸ res_dvd k a)) (by omega) (by omega)
        omega
      · have := eq_zero_of_dvd (by omega) (dvd_diff (h ▸ res_dvd k z) (hrb ▸ res_dvd k b)) (by omega) (by omega)
        omega
      · have := eq_zero_of_dvd (by omega) (dvd_diff (h ▸ res_dvd k z) (hrc ▸ res_dvd k c)) (by omega) (by omega)
        omega
    rw [hsucc]
    constructor
    · intro h5 h6
      exact hind _ h6 h5
    · intro h5
      by_contra h6
      exact hnf ⟨h5, h6⟩
  have fa := hz a (Or.inl hra)
  have fb := hz b (Or.inr (Or.inl hrb))
  have fc := hz c (Or.inr (Or.inr hrc))
  have r1 : ∀ z, a < z → z ≤ b → (res k z ∈ S ↔ (z - a) % 2 = 0) :=
    run_parity (X := fun z => res k z ∈ S) fa.2 (fun z h1 h2 => hstep z h1 (by omega) (by omega) (by omega))
  have r2 : ∀ z, b < z → z ≤ c → (res k z ∈ S ↔ (z - b) % 2 = 0) :=
    run_parity (X := fun z => res k z ∈ S) fb.2 (fun z h1 h2 => hstep z (by omega) (by omega) (by omega) (by omega))
  have r3 : ∀ z, c < z → z ≤ a + (2 * k + 3) → (res k z ∈ S ↔ (z - c) % 2 = 0) :=
    run_parity (X := fun z => res k z ∈ S) fc.2 (fun z h1 h2 => hstep z (by omega) h2 (by omega) (by omega))
  have p1 : (b - a) % 2 = 1 := by
    have := (not_congr (r1 b (by omega) le_rfl)).mp fb.1
    omega
  have p2 : (c - b) % 2 = 1 := by
    have := (not_congr (r2 c (by omega) le_rfl)).mp fc.1
    omega
  refine ⟨a, b, c, ⟨by omega, by omega, by omega, p1, p2⟩, fun i w hw1 hw2 hd => ?_⟩
  rw [← res_eq hd]
  change res k w ∈ S ↔ Elt a b c w
  unfold Elt
  by_cases hwb : w ≤ b
  · rw [r1 w hw1 hwb]
    omega
  · by_cases hwc : w ≤ c
    · rw [r2 w (by omega) hwc]
      omega
    · rw [r3 w (by omega) hw2]
      omega

/-! ### Steps -/

theorem adj_of_forall {k : ℕ} (hk : 1 ≤ k) {u v : SGVert (2 * k + 3) k}
    (h : ∀ i, i ∈ u.1 → i ∈ v.1 → False) : (SG (2 * k + 3) k).Adj u v := by
  refine ⟨?_, Finset.disjoint_left.mpr (fun i hi hi' => h i hi hi')⟩
  intro he
  have hc := u.2.1
  have h0 : u.1 = ∅ := Finset.eq_empty_of_forall_notMem (fun i hi => h i hi (he ▸ hi))
  rw [h0, Finset.card_empty] at hc
  omega

/-- Adjacency from the particles: no element of one window is an element of both vertices. -/
theorem adj_of_elt {k : ℕ} (hk : 1 ≤ k) {u v : SGVert (2 * k + 3) k} {a b c a' b' c' : ℤ} (hu : IsP u a b c)
    (hv : IsP v a' b' c') (h1 : a' ≤ a + 3) (h2 : a ≤ a' + 3)
    (h : ∀ w w' : ℤ, a < w → w ≤ a + (2 * k + 3) → a' < w' → w' ≤ a' + (2 * k + 3) →
      (w - w' = -(2 * (k : ℤ) + 3) ∨ w - w' = 0 ∨ w - w' = 2 * (k : ℤ) + 3) → Elt a b c w → Elt a' b' c' w' → False) :
    (SG (2 * k + 3) k).Adj u v := by
  apply adj_of_forall hk
  intro i hi hi'
  obtain ⟨w, w1, w2, w3⟩ := exists_lift k a ((i : ℕ) : ℤ)
  obtain ⟨w', w1', w2', w3'⟩ := exists_lift k a' ((i : ℕ) : ℤ)
  exact h w w' w1 w2 w1' w2' (dvd_cases (by omega) (dvd_diff w3 w3') (by omega) (by omega))
    ((hu.mem i w w1 w2 w3).mp hi) ((hv.mem i w' w1' w2' w3').mp hi')

/-- **Moving every particle by `±1`** gives a neighbour (Lemma 6.2 (1)). That the new
particles are again in the order `a' < b' < c' < a' + n` says that no two particles at distance `1` move towards each
other. -/
theorem adj_step {k : ℕ} (hk : 1 ≤ k) {u v : SGVert (2 * k + 3) k} {a b c a' b' c' : ℤ} (hu : IsP u a b c)
    (hv : IsP v a' b' c') (ha : a' = a + 1 ∨ a' = a - 1) (hb : b' = b + 1 ∨ b' = b - 1)
    (hc : c' = c + 1 ∨ c' = c - 1) : (SG (2 * k + 3) k).Adj u v := by
  refine adj_of_elt hk hu hv (by omega) (by omega) (fun w w' w1 w2 w1' w2' hd e e' => ?_)
  obtain ⟨t1, t2, t3, t4, t5⟩ := hu.tri
  obtain ⟨t1', t2', t3', t4', t5'⟩ := hv.tri
  clear hu hv
  unfold Elt at e e'
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hd with hd | hd | hd <;> omega

/-- Lemma 6.2 (2), a step of length `1`: two vertices with particles `q, m, m + 1` and `q + 1, m', m' + 1` are
adjacent. -/
theorem adj_lump1 {k : ℕ} (hk : 1 ≤ k) {u v : SGVert (2 * k + 3) k} {q m m' : ℤ} (hu : IsP u q m (m + 1))
    (hv : IsP v (q + 1) m' (m' + 1)) : (SG (2 * k + 3) k).Adj u v := by
  refine adj_of_elt hk hu hv (by omega) (by omega) (fun w w' w1 w2 w1' w2' hd e e' => ?_)
  obtain ⟨t1, t2, t3, t4, t5⟩ := hu.tri
  obtain ⟨t1', t2', t3', t4', t5'⟩ := hv.tri
  clear hu hv
  unfold Elt at e e'
  rcases hd with hd | hd | hd <;> omega

/-- Lemma 6.2 (2), a step of length `3`: the vertex with particles `q, m, m + 1` is adjacent to the one with particles
`q + 3` and `q + 1, q + 2` (here listed as `q + n + 1, q + n + 2`). -/
theorem adj_lump3 {k : ℕ} (hk : 1 ≤ k) {u v : SGVert (2 * k + 3) k} {q m : ℤ} (hu : IsP u q m (m + 1))
    (hv : IsP v (q + 3) (q + (2 * k + 3) + 1) (q + (2 * k + 3) + 1 + 1)) : (SG (2 * k + 3) k).Adj u v := by
  refine adj_of_elt hk hu hv (by omega) (by omega) (fun w w' w1 w2 w1' w2' hd e e' => ?_)
  obtain ⟨t1, t2, t3, t4, t5⟩ := hu.tri
  clear hu hv
  unfold Elt at e e'
  rcases hd with hd | hd | hd <;> omega

/-- Lemma 6.2 (2), a step of length `3` in the other direction: the vertex with particles `q, m, m + 1` is adjacent to
the one with particles `q - 3, q - 2, q - 1`. -/
theorem adj_lump3' {k : ℕ} (hk : 1 ≤ k) {u v : SGVert (2 * k + 3) k} {q m : ℤ} (hu : IsP u q m (m + 1))
    (hv : IsP v (q - 3) (q - 2) (q - 2 + 1)) : (SG (2 * k + 3) k).Adj u v := by
  refine adj_of_elt hk hu hv (by omega) (by omega) (fun w w' w1 w2 w1' w2' hd e e' => ?_)
  obtain ⟨t1, t2, t3, t4, t5⟩ := hu.tri
  clear hu hv
  unfold Elt at e e'
  rcases hd with hd | hd | hd <;> omega

end SGDiam.R3
