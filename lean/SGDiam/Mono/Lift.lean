import SGDiam.Rot
import SGDiam.Mono.Near

/-!
# Lifting distances from `SG(n,k)` to `SG(n+1,k)`

Lemmas 5.1 and 5.2 of the note. `Merge w y` says that `w` is mergeable at `z = y + 1`: `w` contains neither both of
`z - 1, z + 1` nor both of `z, z + 2`.

* `phi c`: the map from `C_n` to `C_{n+1}` that splits the last position `n - 1` into `n - 1` and `n`; `c` chooses one
  of the two. `liftV c A` is the image of the vertex `A`, again a vertex, and images of adjacent vertices are adjacent
  for any choices (`liftV_adj`), and different vertices have different images (`liftV_injective`). This is Lemma 5.1
  for the last position; the other positions are reduced to it by a rotation.
* `edist_le_of_merge` (Lemma 5.2): if `u` and `v` are mergeable at a common position, then `d(u,v)` is at most the
  maximum of `2` and `D(SG(n,k))`.
* `allBad_of_no_merge`: a pair without a common position satisfies (F), (J), (L) (the direction of Lemma 5.3 that is
  used).
-/

namespace SGDiam.Mono

open SGCrit

/-- `w` is mergeable at the position after `y`. -/
def Merge {N : ℕ} (w : Finset (Fin N)) (y : Fin N) : Prop :=
  ¬ (y ∈ w ∧ cycSucc (cycSucc y) ∈ w) ∧ ¬ (cycSucc y ∈ w ∧ cycSucc (cycSucc (cycSucc y)) ∈ w)

/-- Lemma 5.3, the direction used: without a common merging position, (F), (J) and (L) hold. -/
theorem allBad_of_no_merge {N : ℕ} {u v : Finset (Fin N)} (h : ∀ y, ¬ (Merge u y ∧ Merge v y)) : AllBad u v where
  noEE i h1 h2 := by
    refine h (cycPred i) ?_
    unfold Merge
    rw [cycSucc_cycPred]
    exact ⟨⟨fun e => h2.1 e.2, fun e => h1.1 e.1⟩, ⟨fun e => h2.2 e.2, fun e => h1.2 e.1⟩⟩
  noUEV i h1 h2 h3 :=
    h i ⟨⟨fun e => h3.2 e.2, fun e => h2.1 e.1⟩, ⟨fun e => h1.2 e.1, fun e => h2.2 e.1⟩⟩
  noVEU i h1 h2 h3 :=
    h i ⟨⟨fun e => h1.2 e.1, fun e => h2.1 e.1⟩, ⟨fun e => h3.2 e.2, fun e => h2.2 e.1⟩⟩
  noEUVE i h1 h2 h3 h4 :=
    h i ⟨⟨fun e => h1.1 e.1, fun e => h4.1 e.2⟩, ⟨fun e => h1.2 e.1, fun e => h2.2 e.1⟩⟩
  noEVUE i h1 h2 h3 h4 :=
    h i ⟨⟨fun e => h1.1 e.1, fun e => h2.2 e.1⟩, ⟨fun e => h1.2 e.1, fun e => h4.2 e.2⟩⟩

/-- The map from `C_n` to `C_{n+1}` that splits the last position `n - 1` into `n - 1` and `n`; `c` chooses one. -/
def phi {n : ℕ} (c : Bool) (i : Fin n) : Fin (n + 1) :=
  ⟨if c = true ∧ i.val + 1 = n then n else i.val, by
    have := i.isLt
    split_ifs <;> omega⟩

theorem phi_val_last {n : ℕ} {c : Bool} {i : Fin n} (h1 : c = true) (h2 : i.val + 1 = n) : (phi c i).val = n := by
  show (if c = true ∧ i.val + 1 = n then n else i.val) = n
  split_ifs with h
  · rfl
  · exact absurd ⟨h1, h2⟩ h

theorem phi_val_of_not {n : ℕ} {c : Bool} {i : Fin n} (h : ¬ (c = true ∧ i.val + 1 = n)) : (phi c i).val = i.val := by
  show (if c = true ∧ i.val + 1 = n then n else i.val) = i.val
  split_ifs
  rfl

theorem phi_eq {n : ℕ} {c c' : Bool} {i j : Fin n} (h : phi c i = phi c' j) : i = j := by
  have h' : (phi c i).val = (phi c' j).val := congrArg Fin.val h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  by_cases h1 : c = true ∧ i.val + 1 = n <;> by_cases h2 : c' = true ∧ j.val + 1 = n
  · have := h1.2
    have := h2.2
    omega
  · rw [phi_val_last h1.1 h1.2, phi_val_of_not h2] at h'
    omega
  · rw [phi_val_of_not h1, phi_val_last h2.1 h2.2] at h'
    omega
  · rw [phi_val_of_not h1, phi_val_of_not h2] at h'
    exact h'

theorem phi_injective {n : ℕ} (c : Bool) : Function.Injective (phi c : Fin n → Fin (n + 1)) := fun _ _ h => phi_eq h

theorem phi_indep {n : ℕ} {A : Finset (Fin n)} (hA : CycIndep A) (c : Bool) :
    CycIndep (A.map ⟨phi c, phi_injective c⟩) := by
  intro x hx hx'
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j, hj, hij⟩ := Finset.mem_map.mp hx'
  have hv : (phi c j).val = (cycSucc (phi c i)).val := congrArg Fin.val hij
  have hil := i.isLt
  have hjl := j.isLt
  have hcon : cycSucc i ≠ j := fun e => hA i hi (e ▸ hj)
  apply hcon
  apply Fin.ext
  by_cases h1 : c = true ∧ i.val + 1 = n
  · rw [cycSucc_val_of_eq (by rw [phi_val_last h1.1 h1.2])] at hv
    rw [cycSucc_val_of_eq h1.2]
    by_cases h2 : c = true ∧ j.val + 1 = n
    · rw [phi_val_last h2.1 h2.2] at hv
      omega
    · rw [phi_val_of_not h2] at hv
      exact hv.symm
  · rw [cycSucc_val_of_lt (by rw [phi_val_of_not h1]; omega), phi_val_of_not h1] at hv
    by_cases h2 : c = true ∧ j.val + 1 = n
    · rw [phi_val_last h2.1 h2.2] at hv
      exact absurd ⟨h2.1, hv.symm⟩ h1
    · rw [phi_val_of_not h2] at hv
      rw [cycSucc_val_of_lt (by omega)]
      exact hv.symm

/-- The image of a vertex of `SG(n,k)` in `SG(n+1,k)`. -/
def liftV {n k : ℕ} (c : Bool) (A : SGVert n k) : SGVert (n + 1) k :=
  ⟨A.1.map ⟨phi c, phi_injective c⟩, (Finset.card_map _).trans A.2.1, phi_indep A.2.2 c⟩

/-- Lemma 5.1, for the last position: images of adjacent vertices are adjacent, for any choices. -/
theorem liftV_adj {n k : ℕ} (hk : 1 ≤ k) {A A' : SGVert n k} (h : (SG n k).Adj A A') (c c' : Bool) :
    (SG (n + 1) k).Adj (liftV c A) (liftV c' A') := by
  apply adj_of_disj hk
  intro x hx hx'
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j, hj, hij⟩ := Finset.mem_map.mp hx'
  have e : j = i := phi_eq hij
  exact Finset.disjoint_left.mp h.2 hi (e ▸ hj)

/-- Lemma 5.1, for the last position: different vertices have different images, for any choices. -/
theorem liftV_injective {n k : ℕ} {A A' : SGVert n k} {c c' : Bool} (h : liftV c A = liftV c' A') : A = A' := by
  have h1 : A.1.map ⟨phi c, phi_injective c⟩ = A'.1.map ⟨phi c', phi_injective c'⟩ := congrArg Subtype.val h
  apply Subtype.ext
  ext i
  constructor
  · intro hi
    have h2 : phi c i ∈ A.1.map ⟨phi c, phi_injective c⟩ := Finset.mem_map.mpr ⟨i, hi, rfl⟩
    rw [h1] at h2
    obtain ⟨j, hj, hij⟩ := Finset.mem_map.mp h2
    have e : j = i := phi_eq hij
    exact e ▸ hj
  · intro hi
    have h2 : phi c' i ∈ A'.1.map ⟨phi c', phi_injective c'⟩ := Finset.mem_map.mpr ⟨i, hi, rfl⟩
    rw [← h1] at h2
    obtain ⟨j, hj, hij⟩ := Finset.mem_map.mp h2
    have e : j = i := phi_eq hij
    exact e ▸ hj

/-- A vertex is adjacent to its rotation by one position. -/
theorem adj_rot_one {n k : ℕ} (hk : 1 ≤ k) (A : SGVert n k) : (SG n k).Adj A (rotV 1 A) := by
  apply adj_of_disj hk
  intro x hx hx'
  obtain ⟨z, hz, hzx⟩ := mem_rotSet.mp hx'
  have e : cycSucc z = x := hzx
  exact A.2.2 z hz (e ▸ hx)

/-- A vertex that is mergeable at the last position but one is an image. -/
theorem exists_liftV {n k : ℕ} (hn : 2 ≤ n) (u : SGVert (n + 1) k) (y : Fin (n + 1)) (hy : y.val + 2 = n)
    (h : Merge u.1 y) : ∃ c A, liftV c A = u := by
  classical
  have s1 : (cycSucc y).val = n - 1 := by
    rw [cycSucc_val_of_lt (by omega)]
    omega
  have s2 : (cycSucc (cycSucc y)).val = n := by
    rw [cycSucc_val_of_lt (by omega)]
    omega
  have s3 : (cycSucc (cycSucc (cycSucc y))).val = 0 := cycSucc_val_of_eq (by omega)
  obtain ⟨c, hc⟩ : ∃ c : Bool, c = decide (cycSucc (cycSucc y) ∈ u.1) := ⟨_, rfl⟩
  have hc' : c = true ↔ cycSucc (cycSucc y) ∈ u.1 := by rw [hc, decide_eq_true_eq]
  have hr : ∀ x ∈ u.1, ∃ i : Fin n, phi c i = x := by
    intro x hx
    have hxl := x.isLt
    by_cases hxn : x.val = n
    · have hxe : x = cycSucc (cycSucc y) := Fin.ext (by omega)
      refine ⟨⟨n - 1, by omega⟩, Fin.ext ?_⟩
      rw [phi_val_last (hc'.mpr (hxe ▸ hx)) (Nat.sub_add_cancel (by omega)), hxn]
    · refine ⟨⟨x.val, by omega⟩, Fin.ext (phi_val_of_not ?_)⟩
      rintro ⟨h1, h2⟩
      have h2' : x.val + 1 = n := h2
      have hxe : x = cycSucc y := Fin.ext (by omega)
      exact u.2.2 x hx (by rw [hxe]; exact hc'.mp h1)
  obtain ⟨A0, hA0⟩ : ∃ A0 : Finset (Fin n), ∀ i, i ∈ A0 ↔ phi c i ∈ u.1 :=
    ⟨Finset.univ.filter (fun i => phi c i ∈ u.1), fun i => by rw [Finset.mem_filter]; exact
      ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩⟩
  have hmap : A0.map ⟨phi c, phi_injective c⟩ = u.1 := by
    ext x
    rw [Finset.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (hA0 i).mp hi
    · intro hx
      obtain ⟨i, hi⟩ := hr x hx
      exact ⟨i, (hA0 i).mpr (hi ▸ hx), hi⟩
  have hcard : A0.card = k := by
    rw [← Finset.card_map ⟨phi c, phi_injective c⟩, hmap]
    exact u.2.1
  have hind : CycIndep A0 := by
    intro i hi hi'
    have hi1 := (hA0 i).mp hi
    have hi2 := (hA0 _).mp hi'
    have hil := i.isLt
    by_cases h1 : i.val + 1 < n
    · have e0 : (cycSucc i).val = i.val + 1 := cycSucc_val_of_lt h1
      have e1 : (phi c i).val = i.val := phi_val_of_not (fun h => by have := h.2; omega)
      by_cases h2 : c = true ∧ (cycSucc i).val + 1 = n
      · have e2 : (phi c (cycSucc i)).val = n := phi_val_last h2.1 h2.2
        have h3 := h2.2
        have t1 : phi c i = y := Fin.ext (by omega)
        have t2 : phi c (cycSucc i) = cycSucc (cycSucc y) := Fin.ext (by omega)
        exact h.1 ⟨t1 ▸ hi1, t2 ▸ hi2⟩
      · have e2 : (phi c (cycSucc i)).val = i.val + 1 := by rw [phi_val_of_not h2, e0]
        have t1 : cycSucc (phi c i) = phi c (cycSucc i) := Fin.ext (by rw [cycSucc_val_of_lt (by omega), e1, e2])
        exact u.2.2 _ hi1 (t1 ▸ hi2)
    · have e0 : (cycSucc i).val = 0 := cycSucc_val_of_eq (by omega)
      have e2 : (phi c (cycSucc i)).val = 0 := by
        rw [phi_val_of_not (fun h => by have := h.2; omega), e0]
      by_cases h2 : c = true
      · have e1 : (phi c i).val = n := phi_val_last h2 (by omega)
        have t1 : cycSucc (phi c i) = phi c (cycSucc i) := Fin.ext (by rw [cycSucc_val_of_eq (by omega), e2])
        exact u.2.2 _ hi1 (t1 ▸ hi2)
      · have e1 : (phi c i).val = i.val := phi_val_of_not (fun h => h2 h.1)
        have t1 : phi c i = cycSucc y := Fin.ext (by omega)
        have t2 : phi c (cycSucc i) = cycSucc (cycSucc (cycSucc y)) := Fin.ext (by omega)
        exact h.2 ⟨t1 ▸ hi1, t2 ▸ hi2⟩
  exact ⟨c, ⟨A0, hcard, hind⟩, Subtype.ext hmap⟩

theorem merge_rotV {N k : ℕ} (a : ℕ) (w : SGVert N k) {y : Fin N} (h : Merge w.1 y) :
    Merge (rotV a w).1 (rot a y) := by
  unfold Merge at h ⊢
  rw [← rot_cycSucc, ← rot_cycSucc, ← rot_cycSucc, rotV_val, rot_mem_rotSet, rot_mem_rotSet, rot_mem_rotSet,
    rot_mem_rotSet]
  exact h

/-- Lemma 5.2: distances of vertices that are mergeable at a common position. -/
theorem edist_le_of_merge {n k : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) {u v : SGVert (n + 1) k} {y : Fin (n + 1)}
    (hu : Merge u.1 y) (hv : Merge v.1 y) : (SG (n + 1) k).edist u v ≤ max 2 (SG n k).ediam := by
  classical
  have hyl := y.isLt
  obtain ⟨a, ha, hay⟩ : ∃ a ≤ n + 1, (y.val + a) % (n + 1) = n - 2 := by
    by_cases h : y.val ≤ n - 2
    · refine ⟨n - 2 - y.val, by omega, ?_⟩
      rw [show y.val + (n - 2 - y.val) = n - 2 by omega]
      exact Nat.mod_eq_of_lt (by omega)
    · refine ⟨n - 2 + (n + 1) - y.val, by omega, ?_⟩
      rw [show y.val + (n - 2 + (n + 1) - y.val) = n - 2 + (n + 1) by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
  have hy' : (rot a y).val + 2 = n := by
    rw [rot_val, hay]
    omega
  rw [← edist_rotV ha u v]
  obtain ⟨c, A, hA⟩ := exists_liftV hn _ _ hy' (merge_rotV a u hu)
  obtain ⟨c', A', hA'⟩ := exists_liftV hn _ _ hy' (merge_rotV a v hv)
  rw [← hA, ← hA']
  by_cases he : A = A'
  · subst he
    refine le_trans ?_ (le_max_left _ _)
    have hQ : (SG n k).Adj A (rotV 1 A) := adj_rot_one hk A
    exact edist_le_two (liftV_adj hk hQ c false) (liftV_adj hk hQ c' false).symm
  · refine le_trans ?_ (le_max_right _ _)
    obtain ⟨f, hf⟩ : ∃ f : SG n k →g SG (n + 1) k, ∀ X, f X = liftV (if X = A then c else c') X :=
      ⟨⟨fun X => liftV (if X = A then c else c') X, fun h => liftV_adj hk h _ _⟩, fun _ => rfl⟩
    have h1 := edist_hom_le f A A'
    have e1 : f A = liftV c A := by
      rw [hf]
      split_ifs with h
      · rfl
      · exact absurd rfl h
    have e2 : f A' = liftV c' A' := by
      rw [hf]
      split_ifs with h
      · exact absurd h.symm he
      · rfl
    rw [e1, e2] at h1
    exact h1.trans SimpleGraph.edist_le_ediam

end SGDiam.Mono
