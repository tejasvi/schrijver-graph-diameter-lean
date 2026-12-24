import SGDiam.Mono.Lower
import SGDiam.Mono.Upper

/-!
# `D(SG(2k+r,k)) = 4` for `2⌈k/3⌉ ≤ r ≤ k - 3` (Corollary 4.4 of the note)

The upper bound is Theorem 4.3 of the note. The note takes the lower bound from Corollary 4 of Ledezma, Pastine, Torres
and Valencia-Pabon; here it is proved directly, for `1 ≤ r ≤ k - 3` (`four_le_ediam_of_le`).

A vertex is *tight* if every gap (maximal set of consecutive positions outside the vertex) has at most two elements. A
vertex has `k` gaps, and an independent set contains at most one element of a gap with at most two elements. So a
neighbour of a tight vertex has exactly one element in each gap; in particular it contains every gap with one element
(`succ_mem_of_tight`). Let `u` and `v` be tight vertices such that the first elements of `u` are `0, 2, 4, 6` and those
of `v` are `0, 2, 5` (`exists_tight1`, `exists_tight2`). Then every neighbour of `u` contains `1` and `5`, and every
neighbour of `v` contains `1`. So `u` and `v` are not adjacent, since both contain `0`; they have no common neighbour,
since `v` contains `5`; and there is no walk of length `3`, since two vertices that contain `1` are not adjacent.
-/

namespace SGDiam.Mono

open SGCrit

variable {N : ℕ}

/-- Every gap of `S` has at most two elements. -/
def Tight (S : Finset (Fin N)) : Prop := ∀ i, i ∉ S → cycPred i ∈ S ∨ cycPred (cycPred i) ∈ S

/-- A neighbour of a tight vertex `u` contains every gap of `u` with one element. -/
theorem succ_mem_of_tight {k : ℕ} {u w : SGVert N k} (hu : Tight u.1) (hw : (SG N k).Adj u w) {a : Fin N}
    (ha : a ∈ u.1) (ha2 : cycSucc (cycSucc a) ∈ u.1) : cycSucc a ∈ w.1 := by
  have hd : ∀ i, i ∈ u.1 → i ∉ w.1 := fun i hi => Finset.disjoint_left.mp hw.2 hi
  by_contra hno
  -- split `w` by the position before each element, and count from there
  have h1 := cnt_or (P := fun i => i ∈ w.1) (Q := fun i => i ∈ w.1 ∧ cycPred i ∈ u.1)
    (R := fun i => i ∈ w.1 ∧ cycPred i ∉ u.1) (fun i => by tauto) (fun i e1 e2 => e2.2 e1.2)
  have h2 := cnt_shift (fun i => i ∈ w.1 ∧ cycPred i ∈ u.1)
  have h3 := cnt_shift (fun i => i ∈ w.1 ∧ cycPred i ∉ u.1)
  have h4 := cnt_shift (fun i => cycSucc i ∈ w.1 ∧ cycPred (cycSucc i) ∉ u.1)
  -- both parts are counted by elements of `u` other than `a`
  have h5 := cnt_or
    (P := fun i => (cycSucc i ∈ w.1 ∧ cycPred (cycSucc i) ∈ u.1) ∨
      (cycSucc (cycSucc i) ∈ w.1 ∧ cycPred (cycSucc (cycSucc i)) ∉ u.1))
    (Q := fun i => cycSucc i ∈ w.1 ∧ cycPred (cycSucc i) ∈ u.1)
    (R := fun i => cycSucc (cycSucc i) ∈ w.1 ∧ cycPred (cycSucc (cycSucc i)) ∉ u.1)
    (fun _ => Iff.rfl) (fun i e1 e2 => w.2.2 _ e1.1 e2.1)
  have h6 := cnt_or
    (P := fun i => ((cycSucc i ∈ w.1 ∧ cycPred (cycSucc i) ∈ u.1) ∨
      (cycSucc (cycSucc i) ∈ w.1 ∧ cycPred (cycSucc (cycSucc i)) ∉ u.1)) ∨ i = a)
    (Q := fun i => (cycSucc i ∈ w.1 ∧ cycPred (cycSucc i) ∈ u.1) ∨
      (cycSucc (cycSucc i) ∈ w.1 ∧ cycPred (cycSucc (cycSucc i)) ∉ u.1))
    (R := fun i => i = a) (fun _ => Iff.rfl) (fun i e1 e2 => by
      subst e2
      rcases e1 with e | e
      · exact hno e.1
      · exact hd _ ha2 e.1)
  have h7 : cnt (fun i => ((cycSucc i ∈ w.1 ∧ cycPred (cycSucc i) ∈ u.1) ∨
      (cycSucc (cycSucc i) ∈ w.1 ∧ cycPred (cycSucc (cycSucc i)) ∉ u.1)) ∨ i = a) ≤ cnt (fun i => i ∈ u.1) := by
    refine cnt_mono fun i hi => ?_
    rcases hi with (e | e) | e
    · have e' := e.2
      rwa [cycPred_cycSucc] at e'
    · have e1 : cycSucc (cycSucc i) ∉ u.1 := fun e2 => hd _ e2 e.1
      rcases hu _ e1 with e2 | e2
      · exact absurd e2 e.2
      · rwa [cycPred_cycSucc, cycPred_cycSucc] at e2
    · rw [e]
      exact ha
  rw [cnt_single] at h6
  rw [cnt_mem, u.2.1] at h7
  rw [cnt_mem, w.2.1] at h1
  omega

/-- If `f` increases by at least `2` in every step and `f j + 2 ≤ N` for `j < k`, then `f 0, …, f (k-1)` are the
elements of a vertex of `SG(N,k)`. -/
theorem exists_of_seq {k : ℕ} (f : ℕ → ℕ) (hf : ∀ i j, i < j → f i + 2 ≤ f j) (hN : ∀ j, j < k → f j + 2 ≤ N) :
    ∃ v : SGVert N k, ∀ i : Fin N, i ∈ v.1 ↔ ∃ j, j < k ∧ i.val = f j := by
  classical
  let g : Fin k → Fin N := fun j => ⟨f j.val, by
    have := hN j.val j.isLt
    omega⟩
  have hinj : Function.Injective g := by
    intro a b hab
    have h3 : f a.val = f b.val := congrArg Fin.val hab
    rcases lt_trichotomy a.val b.val with h | h | h
    · have := hf _ _ h
      omega
    · exact Fin.ext h
    · have := hf _ _ h
      omega
  have hmem : ∀ i : Fin N, i ∈ Finset.univ.image g ↔ ∃ j, j < k ∧ i.val = f j := by
    intro i
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, -, rfl⟩
      exact ⟨j.val, j.isLt, rfl⟩
    · rintro ⟨j, hj, h⟩
      exact ⟨⟨j, hj⟩, Finset.mem_univ _, Fin.ext h.symm⟩
  refine ⟨⟨Finset.univ.image g, ?_, ?_⟩, hmem⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro i hi hi'
    obtain ⟨j, hj, h1⟩ := (hmem i).mp hi
    obtain ⟨j', hj', h2⟩ := (hmem _).mp hi'
    have h3 := hN j hj
    rw [cycSucc_val_of_lt (by omega)] at h2
    rcases lt_trichotomy j j' with h | h | h
    · have := hf _ _ h
      omega
    · subst h
      omega
    · have := hf _ _ h
      omega

/-- A tight vertex of `SG(2k+r,k)`, `1 ≤ r ≤ k - 3`, that contains `0, 2, 4, 6`: `k - r` gaps with one element, then `r`
gaps with two elements. -/
theorem exists_tight1 {k r : ℕ} (hr : 1 ≤ r) (h : r + 3 ≤ k) : ∃ u : SGVert (2 * k + r) k, Tight u.1 ∧
    ∀ i : Fin (2 * k + r), i.val = 0 ∨ i.val = 2 ∨ i.val = 4 ∨ i.val = 6 → i ∈ u.1 := by
  obtain ⟨u, hu⟩ := exists_of_seq (N := 2 * k + r) (k := k) (fun j => 2 * j + (j - (k - r)))
    (fun i j hij => by
      show 2 * i + (i - (k - r)) + 2 ≤ 2 * j + (j - (k - r))
      omega)
    (fun j hj => by
      show 2 * j + (j - (k - r)) + 2 ≤ 2 * k + r
      omega)
  refine ⟨u, fun i hi => ?_, fun i hi => (hu i).mpr ⟨i.val / 2, by omega, by omega⟩⟩
  have hil := i.isLt
  have hno : ∀ j, j < k → i.val ≠ 2 * j + (j - (k - r)) := fun j hj e => hi ((hu i).mpr ⟨j, hj, e⟩)
  have h0 := hno 0 (by omega)
  have h1 : (cycPred i).val = i.val - 1 := cycPred_val_of_pos (by omega)
  by_cases hlt : i.val < 2 * (k - r)
  · have h2 := hno (i.val / 2) (by omega)
    exact Or.inl ((hu _).mpr ⟨(i.val - 1) / 2, by omega, by omega⟩)
  · have h2 := hno (k - r + (i.val - 2 * (k - r)) / 3) (by omega)
    by_cases h3 : (i.val - 2 * (k - r)) % 3 = 1
    · exact Or.inl ((hu _).mpr ⟨k - r + (i.val - 2 * (k - r)) / 3, by omega, by omega⟩)
    · have h4 : (cycPred (cycPred i)).val = (cycPred i).val - 1 := cycPred_val_of_pos (by omega)
      exact Or.inr ((hu _).mpr ⟨k - r + (i.val - 2 * (k - r)) / 3, by omega, by omega⟩)

/-- A tight vertex of `SG(2k+r,k)`, `1 ≤ r ≤ k - 3`, that contains `0, 2, 5`: a gap with one element, then `r` gaps with
two elements, then `k - r - 1` gaps with one element. -/
theorem exists_tight2 {k r : ℕ} (hr : 1 ≤ r) (h : r + 3 ≤ k) : ∃ v : SGVert (2 * k + r) k, Tight v.1 ∧
    ∀ i : Fin (2 * k + r), i.val = 0 ∨ i.val = 2 ∨ i.val = 5 → i ∈ v.1 := by
  obtain ⟨v, hv⟩ := exists_of_seq (N := 2 * k + r) (k := k) (fun j => 2 * j + min (j - 1) r)
    (fun i j hij => by
      show 2 * i + min (i - 1) r + 2 ≤ 2 * j + min (j - 1) r
      omega)
    (fun j hj => by
      show 2 * j + min (j - 1) r + 2 ≤ 2 * k + r
      omega)
  refine ⟨v, fun i hi => ?_, fun i hi => (hv i).mpr ⟨i.val / 2, by omega, by omega⟩⟩
  have hil := i.isLt
  have hno : ∀ j, j < k → i.val ≠ 2 * j + min (j - 1) r := fun j hj e => hi ((hv i).mpr ⟨j, hj, e⟩)
  have h0 := hno 0 (by omega)
  have h1 : (cycPred i).val = i.val - 1 := cycPred_val_of_pos (by omega)
  by_cases hlt : i.val < 3 * r + 2
  · have h2 := hno ((i.val + 1) / 3) (by omega)
    by_cases h3 : i.val = 1 ∨ (i.val + 1) % 3 = 1
    · exact Or.inl ((hv _).mpr ⟨i.val / 3, by omega, by omega⟩)
    · have h4 : (cycPred (cycPred i)).val = (cycPred i).val - 1 := cycPred_val_of_pos (by omega)
      exact Or.inr ((hv _).mpr ⟨(i.val + 1) / 3, by omega, by omega⟩)
  · have h2 := hno (r + 1 + (i.val - (3 * r + 2)) / 2) (by omega)
    exact Or.inl ((hv _).mpr ⟨r + 1 + (i.val - 1 - (3 * r + 2)) / 2, by omega, by omega⟩)

/-- `D(SG(2k+r,k)) ≥ 4` for `1 ≤ r ≤ k - 3`. -/
theorem four_le_ediam_of_le {k r : ℕ} (hr : 1 ≤ r) (h : r + 3 ≤ k) : 4 ≤ (SG (2 * k + r) k).ediam := by
  obtain ⟨u, hu, hu'⟩ := exists_tight1 hr h
  obtain ⟨v, hv, hv'⟩ := exists_tight2 hr h
  -- the positions `0`, `1` and `4`, `5`
  obtain ⟨z0, e0⟩ : ∃ z : Fin (2 * k + r), z.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨z4, e4⟩ : ∃ z : Fin (2 * k + r), z.val = 4 := ⟨⟨4, by omega⟩, rfl⟩
  have e1 : (cycSucc z0).val = 1 := by rw [cycSucc_val_of_lt (by omega), e0]
  have e2 : (cycSucc (cycSucc z0)).val = 2 := by rw [cycSucc_val_of_lt (by omega), e1]
  have e5 : (cycSucc z4).val = 5 := by rw [cycSucc_val_of_lt (by omega), e4]
  have e6 : (cycSucc (cycSucc z4)).val = 6 := by rw [cycSucc_val_of_lt (by omega), e5]
  have u1 : ∀ w, (SG (2 * k + r) k).Adj u w → cycSucc z0 ∈ w.1 := fun w hw =>
    succ_mem_of_tight hu hw (hu' _ (by omega)) (hu' _ (by omega))
  have u5 : ∀ w, (SG (2 * k + r) k).Adj u w → cycSucc z4 ∈ w.1 := fun w hw =>
    succ_mem_of_tight hu hw (hu' _ (by omega)) (hu' _ (by omega))
  have v1 : ∀ w, (SG (2 * k + r) k).Adj v w → cycSucc z0 ∈ w.1 := fun w hw =>
    succ_mem_of_tight hv hw (hv' _ (by omega)) (hv' _ (by omega))
  have v5 : cycSucc z4 ∈ v.1 := hv' _ (by omega)
  refine le_trans ?_ (SimpleGraph.edist_le_ediam (u := u) (v := v))
  by_contra hlt
  have h1 : (SG (2 * k + r) k).edist u v ≤ ((3 : ℕ) : ℕ∞) := by
    have := Order.le_of_lt_add_one
      (show (SG (2 * k + r) k).edist u v < 3 + 1 by rw [three_add_one_eq_four]; exact not_le.mp hlt)
    exact_mod_cast this
  obtain ⟨p, hp⟩ := exists_short h1
  rcases walk_cases p hp with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, w, a1, a2⟩ | ⟨-, w, w', a1, a2, a3⟩
  · rw [← e] at v5
    exact u.2.2 z4 (hu' _ (by omega)) v5
  · exact Finset.disjoint_left.mp e.2 (hu' z0 (by omega)) (hv' z0 (by omega))
  · exact Finset.disjoint_left.mp a2.2 (u5 w a1) v5
  · exact Finset.disjoint_left.mp a2.2 (u1 w a1) (v1 w' a3.symm)

/-- **Corollary 4.4 of the note**: `D(SG(2k+r,k)) = 4` for `2⌈k/3⌉ ≤ r ≤ k - 3`. -/
theorem cor44 : stmt_cor44 := by
  intro k r h1 h2
  have hq : (k + r / 2 - 1) / (r / 2) < 4 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  have hle : (SG (2 * k + r) k).ediam ≤ ((4 : ℕ) : ℕ∞) := by
    refine (upper k r (by omega) (by omega)).trans ?_
    have hq' : (k + r / 2 - 1) / (r / 2) + 1 ≤ 4 := by omega
    exact_mod_cast hq'
  have hge : ((4 : ℕ) : ℕ∞) ≤ (SG (2 * k + r) k).ediam := by
    have := four_le_ediam_of_le (k := k) (r := r) (by omega) h2
    exact_mod_cast this
  have he : (SG (2 * k + r) k).ediam = ((4 : ℕ) : ℕ∞) := le_antisymm hle hge
  show (SG (2 * k + r) k).ediam.toNat = 4
  rw [he]
  rfl

end SGDiam.Mono
