import SGCrit.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-!
# Pairs of vertices without a common merging position: counting

Section 5 of the note. Let `u, v` be independent `k`-subsets of the cycle `C_N`. A position has type `U` if it lies in
`u` only, `V` if it lies in `v` only, `B` if it lies in both and `E` if it lies in neither. In the note the pair is
*all-bad* if there is no position `z` at which both `u` and `v` are mergeable, and Lemma 5.3 describes these pairs by
(F), (J) and (L). `AllBad u v` states (F), (J), (L) with the cyclic successor:

* (F) no two consecutive positions have type `E`;
* (J) no `E` has one neighbour of type `U` and the other one of type `V`;
* (L) no two consecutive letters (positions of type `U` or `V`) have an `E` on both sides.

`cnt P` is the number of positions with property `P`. The count identities of the note are proved by comparing the
types of `i` and of its successor (`cnt_shift`, `cnt_or`), without blocks: `inc_eq` says that there are as many steps
from `U` to `E` as from `E` to `V`, and `inc_add` that the `E`'s have `N - 2k` neighbours of type `U` in total.
-/

namespace SGDiam.Mono

open SGCrit

variable {N : ℕ}

open Classical in
/-- The number of positions with property `P`. -/
noncomputable def cnt (P : Fin N → Prop) : ℕ := (Finset.univ.filter P).card

theorem cnt_congr {P Q : Fin N → Prop} (h : ∀ i, P i ↔ Q i) : cnt P = cnt Q := by
  have : P = Q := funext fun i => propext (h i)
  rw [this]

theorem cnt_mono {P Q : Fin N → Prop} (h : ∀ i, P i → Q i) : cnt P ≤ cnt Q := by
  classical
  unfold cnt
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, h i hi.2⟩

/-- Counting by the property of the successor. -/
theorem cnt_shift (P : Fin N → Prop) : cnt (fun i => P (cycSucc i)) = cnt P := by
  classical
  unfold cnt
  apply Finset.card_bij (fun i _ => cycSucc i)
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, hi.2⟩
  · intro i _ j _ h
    exact cycSucc_injective h
  · intro j hj
    rw [Finset.mem_filter] at hj
    exact ⟨cycPred j, by rw [Finset.mem_filter, cycSucc_cycPred]; exact ⟨Finset.mem_univ _, hj.2⟩, cycSucc_cycPred j⟩

theorem cnt_or {P Q R : Fin N → Prop} (h : ∀ i, P i ↔ Q i ∨ R i) (hd : ∀ i, Q i → ¬ R i) :
    cnt P = cnt Q + cnt R := by
  classical
  unfold cnt
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_filter, Finset.mem_filter, h]
    tauto
  · rw [Finset.disjoint_left]
    intro i hi hi'
    rw [Finset.mem_filter] at hi hi'
    exact hd i hi.2 hi'.2

theorem cnt_le_or {P Q R : Fin N → Prop} (h : ∀ i, P i → Q i ∨ R i) : cnt P ≤ cnt Q + cnt R := by
  classical
  unfold cnt
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro i hi
  rw [Finset.mem_filter] at hi
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  rcases h i hi.2 with h' | h'
  · exact Or.inl ⟨hi.1, h'⟩
  · exact Or.inr ⟨hi.1, h'⟩

theorem cnt_mem (S : Finset (Fin N)) : cnt (fun i => i ∈ S) = S.card := by
  classical
  have key : ∀ P : Fin N → Prop, (∀ i, P i ↔ i ∈ S) → cnt P = S.card := by
    intro P hP
    unfold cnt
    congr 1
    ext i
    rw [Finset.mem_filter, hP]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩
  exact key _ (fun _ => Iff.rfl)

theorem cnt_true : cnt (fun _ : Fin N => True) = N := by
  classical
  unfold cnt
  rw [Finset.filter_true, Finset.card_univ, Fintype.card_fin]

/-- Type `U` for the pair `(u, v)`: in `u` only. Type `V` is `Only v u`. -/
def Only (u v : Finset (Fin N)) (i : Fin N) : Prop := i ∈ u ∧ i ∉ v

/-- Type `E`: in neither set. -/
def Out (u v : Finset (Fin N)) (i : Fin N) : Prop := i ∉ u ∧ i ∉ v

/-- Type `B`: in both sets. -/
def Both (u v : Finset (Fin N)) (i : Fin N) : Prop := i ∈ u ∧ i ∈ v

/-- The conditions (F), (J), (L) of Lemma 5.3 of the note, stated with the cyclic successor. -/
structure AllBad (u v : Finset (Fin N)) : Prop where
  /-- (F) -/
  noEE : ∀ i, Out u v i → ¬ Out u v (cycSucc i)
  /-- (J), first a neighbour of type `U`, then one of type `V` -/
  noUEV : ∀ i, Only u v i → Out u v (cycSucc i) → ¬ Only v u (cycSucc (cycSucc i))
  /-- (J), first a neighbour of type `V`, then one of type `U` -/
  noVEU : ∀ i, Only v u i → Out u v (cycSucc i) → ¬ Only u v (cycSucc (cycSucc i))
  /-- (L), a block `UV` -/
  noEUVE : ∀ i, Out u v i → Only u v (cycSucc i) → Only v u (cycSucc (cycSucc i)) →
    ¬ Out u v (cycSucc (cycSucc (cycSucc i)))
  /-- (L), a block `VU` -/
  noEVUE : ∀ i, Out u v i → Only v u (cycSucc i) → Only u v (cycSucc (cycSucc i)) →
    ¬ Out u v (cycSucc (cycSucc (cycSucc i)))

theorem out_comm {u v : Finset (Fin N)} {i : Fin N} : Out u v i ↔ Out v u i := and_comm

theorem AllBad.symm {u v : Finset (Fin N)} (h : AllBad u v) : AllBad v u where
  noEE i h1 h2 := h.noEE i (out_comm.mp h1) (out_comm.mp h2)
  noUEV i h1 h2 h3 := h.noVEU i h1 (out_comm.mp h2) h3
  noVEU i h1 h2 h3 := h.noUEV i h1 (out_comm.mp h2) h3
  noEUVE i h1 h2 h3 h4 := h.noEVUE i (out_comm.mp h1) h2 h3 (out_comm.mp h4)
  noEVUE i h1 h2 h3 h4 := h.noEUVE i (out_comm.mp h1) h2 h3 (out_comm.mp h4)

/-- `|u ∖ v| + |u ∩ v| = |u|`. -/
theorem cnt_only_add (u v : Finset (Fin N)) : cnt (Only u v) + cnt (Both u v) = u.card := by
  rw [← cnt_mem u]
  refine (cnt_or (fun i => ?_) (fun i h h' => h.2 h'.2)).symm
  unfold Only Both
  tauto

theorem cnt_both_comm (u v : Finset (Fin N)) : cnt (Both u v) = cnt (Both v u) :=
  cnt_congr fun _ => and_comm

theorem cnt_out_comm (u v : Finset (Fin N)) : cnt (Out u v) = cnt (Out v u) :=
  cnt_congr fun _ => and_comm

/-- The number of positions of type `E`. -/
theorem cnt_out (u v : Finset (Fin N)) : cnt (Out u v) + u.card + v.card = N + cnt (Both u v) := by
  have h1 : cnt (fun _ : Fin N => True) = cnt (Out u v) + cnt (fun i => i ∈ u ∨ i ∈ v) :=
    cnt_or (fun i => by unfold Out; tauto) (fun i h h' => by unfold Out at h; tauto)
  have h2 : cnt (fun i => i ∈ u ∨ i ∈ v) = cnt (Only u v) + cnt (fun i => i ∈ v) :=
    cnt_or (fun i => by unfold Only; tauto) (fun i h h' => h.2 h')
  have h3 := cnt_only_add u v
  rw [cnt_true] at h1
  rw [cnt_mem] at h2
  omega

section Incidences

variable {u v : Finset (Fin N)} (hu : CycIndep u) (hv : CycIndep v) (hc : u.card = v.card)
include hu hv hc

/-- As many steps from `U` to `E` as from `E` to `V`. -/
theorem inc_eq : cnt (fun i => Only u v i ∧ Out u v (cycSucc i)) = cnt (fun i => Out u v i ∧ Only v u (cycSucc i)) := by
  have h1 : cnt (Only u v) = cnt (fun i => Only u v i ∧ Only v u (cycSucc i)) +
      cnt (fun i => Only u v i ∧ Out u v (cycSucc i)) := by
    refine cnt_or (fun i => ?_) (fun i h h' => h'.2.2 h.2.1)
    have := hu i
    unfold Only Out
    tauto
  have h2 : cnt (fun i => Only v u (cycSucc i)) = cnt (fun i => Only u v i ∧ Only v u (cycSucc i)) +
      cnt (fun i => Out u v i ∧ Only v u (cycSucc i)) := by
    refine cnt_or (fun i => ?_) (fun i h h' => h'.1.1 h.1.1)
    have := hv i
    unfold Only Out
    tauto
  have h3 := cnt_shift (Only v u)
  have h4 := cnt_only_add u v
  have h5 := cnt_only_add v u
  have h6 := cnt_both_comm u v
  omega

/-- The positions of type `E` have `N - 2k` neighbours of type `U` in total (`U → E` steps and `E → U` steps). -/
theorem inc_add (h : ∀ i, Out u v i → ¬ Out u v (cycSucc i)) :
    cnt (fun i => Only u v i ∧ Out u v (cycSucc i)) + cnt (fun i => Out u v i ∧ Only u v (cycSucc i)) +
      u.card + v.card = N := by
  have h1 : cnt (fun i => Out u v (cycSucc i)) = cnt (fun i => Only u v i ∧ Out u v (cycSucc i)) +
      cnt (fun i => (Only v u i ∧ Out u v (cycSucc i)) ∨ Both u v i) := by
    refine cnt_or (fun i => ?_) (fun i h1 h2 => ?_)
    · have h1 := h i
      have h2 := hu i
      have h3 := hv i
      unfold Only Out Both at *
      tauto
    · unfold Only Out Both at *
      tauto
  have h2 : cnt (fun i => (Only v u i ∧ Out u v (cycSucc i)) ∨ Both u v i) =
      cnt (fun i => Only v u i ∧ Out u v (cycSucc i)) + cnt (Both u v) :=
    cnt_or (fun i => Iff.rfl) (fun i h1 h2 => h1.1.2 h2.1)
  have h3 := cnt_shift (Out u v)
  have h4 := cnt_out u v
  have h5 := inc_eq hv hu hc.symm
  have h6 : cnt (fun i => Only v u i ∧ Out v u (cycSucc i)) = cnt (fun i => Only v u i ∧ Out u v (cycSucc i)) :=
    cnt_congr fun i => and_congr_right fun _ => out_comm
  have h7 : cnt (fun i => Out v u i ∧ Only u v (cycSucc i)) = cnt (fun i => Out u v i ∧ Only u v (cycSucc i)) :=
    cnt_congr fun i => and_congr_left fun _ => out_comm
  omega

end Incidences

end SGDiam.Mono
