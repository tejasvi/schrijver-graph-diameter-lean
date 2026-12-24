import SGDiam.Mono.Count
import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Pairs of vertices without a common merging position: distances

Lemma 5.4 of the note. Let `u, v` be vertices of `SG(N,k)` with `AllBad u v`, `s = |u ∩ v|` and `ρ = N - 2k`.

* `near2`: if `s + ρ ≥ k`, the `E`'s contain a common neighbour, so `d(u,v) ≤ 2`.
* `near3`: if `s ≤ ρ`, there is a walk of length `3` through `(v ∖ u) ∪ S₁` and `(u ∖ v) ∪ S₂` with disjoint sets
  `S₁, S₂` of `s` positions of type `E`.
* `near4`: if `k - s ≤ 2ρ`, there is a walk of length `4`: its second inner vertex is
  `(u ∩ v) ∪ S`, where `S` is a stable set of `k - s` letters (`exists_letters`); the first one consists of positions of
  type `E` and of letters of type `V` that are neither ends nor in `S`, and the third one of `E`'s and such letters of
  type `U`.

The set `S` consists of letters next to an `E` (the *ends*); if there are fewer than `k - s` of them, it contains all
ends and further letters that are not next to an end (`Deep`). Their number is bounded below by `cnt_deep`, again
without blocks.
-/

namespace SGDiam.Mono

open SGCrit

variable {N : ℕ}

open Classical in
/-- The set of positions with property `P`. -/
noncomputable def toS (P : Fin N → Prop) : Finset (Fin N) := Finset.univ.filter P

theorem mem_toS {P : Fin N → Prop} {i : Fin N} : i ∈ toS P ↔ P i := by
  classical
  unfold toS
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ i, h⟩⟩

theorem card_toS (P : Fin N → Prop) : (toS P).card = cnt P := rfl

theorem adj_of_disj {k : ℕ} (hk : 1 ≤ k) {u v : SGVert N k} (h : ∀ i, i ∈ u.1 → i ∈ v.1 → False) :
    (SG N k).Adj u v := by
  refine ⟨?_, Finset.disjoint_left.mpr (fun i hi hi' => h i hi hi')⟩
  intro he
  have hc := u.2.1
  have h0 : u.1 = ∅ := Finset.eq_empty_of_forall_notMem (fun i hi => h i hi (he ▸ hi))
  rw [h0, Finset.card_empty] at hc
  omega

/-- An independent set with at least `k` elements contains a vertex. -/
theorem exists_vertex {k : ℕ} {P : Fin N → Prop} (hi : ∀ i, P i → ¬ P (cycSucc i)) (hc : k ≤ cnt P) :
    ∃ w : SGVert N k, ∀ i, i ∈ w.1 → P i := by
  obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq (s := toS P) hc
  refine ⟨⟨t, htc, fun i h1 h2 => ?_⟩, fun i h => mem_toS.mp (ht h)⟩
  exact hi i (mem_toS.mp (ht h1)) (mem_toS.mp (ht h2))

theorem edist_le_two {k : ℕ} {u w v : SGVert N k} (h1 : (SG N k).Adj u w) (h2 : (SG N k).Adj w v) :
    (SG N k).edist u v ≤ 2 :=
  SimpleGraph.edist_le (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil))

theorem edist_le_three {k : ℕ} {u w1 w2 v : SGVert N k} (h1 : (SG N k).Adj u w1) (h2 : (SG N k).Adj w1 w2)
    (h3 : (SG N k).Adj w2 v) : (SG N k).edist u v ≤ 3 :=
  SimpleGraph.edist_le (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3
    SimpleGraph.Walk.nil)))

theorem edist_le_four {k : ℕ} {u w1 w2 w3 v : SGVert N k} (h1 : (SG N k).Adj u w1) (h2 : (SG N k).Adj w1 w2)
    (h3 : (SG N k).Adj w2 w3) (h4 : (SG N k).Adj w3 v) : (SG N k).edist u v ≤ 4 :=
  SimpleGraph.edist_le (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3
    (SimpleGraph.Walk.cons h4 SimpleGraph.Walk.nil))))

/-- Lemma 5.4 (1): the positions of type `E` contain a common neighbour. -/
theorem near2 {k : ℕ} (hk : 1 ≤ k) {u v : SGVert N k} (h : AllBad u.1 v.1) (hs : k ≤ cnt (Out u.1 v.1)) :
    (SG N k).edist u v ≤ 2 := by
  obtain ⟨w, hw⟩ := exists_vertex h.noEE hs
  exact edist_le_two (adj_of_disj hk fun i h1 h2 => (hw i h2).1 h1) (adj_of_disj hk fun i h1 h2 => (hw i h1).2 h2)

/-- Counting by the property of the predecessor. -/
theorem cnt_pred (P : Fin N → Prop) : cnt (fun i => P (cycPred i)) = cnt P := by
  rw [← cnt_shift (fun i => P (cycPred i))]
  exact cnt_congr fun i => by rw [cycPred_cycSucc]

/-- `E`'s whose predecessor has property `P`, counted from the predecessor. -/
theorem cnt_pred_and (P Q : Fin N → Prop) :
    cnt (fun i => P i ∧ Q (cycPred i)) = cnt (fun i => Q i ∧ P (cycSucc i)) := by
  rw [← cnt_shift (fun i => P i ∧ Q (cycPred i))]
  exact cnt_congr fun i => by rw [cycPred_cycSucc]; exact and_comm

/-- Two sets with at least `s` elements each and at least `2s` together contain disjoint `s`-subsets. -/
theorem exists_disjoint_pair {X Y : Finset (Fin N)} {s : ℕ} (hX : s ≤ X.card) (hY : s ≤ Y.card)
    (hXY : 2 * s ≤ (X ∪ Y).card) : ∃ S1 ⊆ X, ∃ S2 ⊆ Y, S1.card = s ∧ S2.card = s ∧ Disjoint S1 S2 := by
  classical
  have hu : (X ∪ Y).card = (X \ Y).card + Y.card := by
    rw [← Finset.sdiff_union_self_eq_union, Finset.card_union_of_disjoint Finset.sdiff_disjoint]
  by_cases h : s ≤ (X \ Y).card
  · obtain ⟨S1, h1, h1c⟩ := Finset.exists_subset_card_eq h
    obtain ⟨S2, h2, h2c⟩ := Finset.exists_subset_card_eq hY
    refine ⟨S1, h1.trans Finset.sdiff_subset, S2, h2, h1c, h2c, ?_⟩
    rw [Finset.disjoint_left]
    intro i hi hi'
    exact (Finset.mem_sdiff.mp (h1 hi)).2 (h2 hi')
  · obtain ⟨S1, h0, h1, h1c⟩ := Finset.exists_subsuperset_card_eq (Finset.sdiff_subset (s := X) (t := Y))
      (n := s) (by omega) hX
    have h3 : Y \ S1 = (X ∪ Y) \ S1 := by
      ext i
      rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_union]
      constructor
      · exact fun hi => ⟨Or.inr hi.1, hi.2⟩
      · rintro ⟨hi | hi, hi'⟩
        · by_contra hn
          exact hi' (h0 (Finset.mem_sdiff.mpr ⟨hi, fun hy => hn ⟨hy, hi'⟩⟩))
        · exact ⟨hi, hi'⟩
    have h4 : s ≤ (Y \ S1).card := by
      rw [h3]
      have := Finset.le_card_sdiff S1 (X ∪ Y)
      omega
    obtain ⟨S2, h2, h2c⟩ := Finset.exists_subset_card_eq h4
    refine ⟨S1, h1, S2, h2.trans Finset.sdiff_subset, h1c, h2c, ?_⟩
    rw [Finset.disjoint_left]
    intro i hi hi'
    exact (Finset.mem_sdiff.mp (h2 hi')).2 hi

/-- `E`'s without a neighbour of type `V`: at least `|E| - ρ` of them. -/
theorem cnt_free {u v : Finset (Fin N)} (hu : CycIndep u) (hv : CycIndep v) (hc : u.card = v.card) (h : AllBad u v) :
    cnt (Both u v) ≤ cnt (fun i => Out u v i ∧ ¬ Only v u (cycSucc i) ∧ ¬ Only v u (cycPred i)) := by
  have h1 : cnt (Out u v) ≤ cnt (fun i => Out u v i ∧ ¬ Only v u (cycSucc i) ∧ ¬ Only v u (cycPred i)) +
      cnt (fun i => (Out u v i ∧ Only v u (cycSucc i)) ∨ (Out u v i ∧ Only v u (cycPred i))) :=
    cnt_le_or fun i hi => by tauto
  have h2 : cnt (fun i => (Out u v i ∧ Only v u (cycSucc i)) ∨ (Out u v i ∧ Only v u (cycPred i))) ≤
      cnt (fun i => Out u v i ∧ Only v u (cycSucc i)) + cnt (fun i => Out u v i ∧ Only v u (cycPred i)) :=
    cnt_le_or fun i hi => hi
  rw [cnt_pred_and] at h2
  have h3 := inc_add hv hu hc.symm h.symm.noEE
  have h4 : cnt (fun i => Only v u i ∧ Out v u (cycSucc i)) = cnt (fun i => Only v u i ∧ Out u v (cycSucc i)) :=
    cnt_congr fun i => and_congr_right fun _ => out_comm
  have h5 : cnt (fun i => Out v u i ∧ Only v u (cycSucc i)) = cnt (fun i => Out u v i ∧ Only v u (cycSucc i)) :=
    cnt_congr fun i => and_congr_left fun _ => out_comm
  have h6 := cnt_out u v
  omega

/-- Lemma 5.4 (2). -/
theorem near3 {k : ℕ} (hk : 1 ≤ k) {u v : SGVert N k} (h : AllBad u.1 v.1)
    (hs : 2 * cnt (Both u.1 v.1) ≤ cnt (Out u.1 v.1)) : (SG N k).edist u v ≤ 3 := by
  have hu := u.2.2
  have hv := v.2.2
  have hc : u.1.card = v.1.card := u.2.1.trans v.2.1.symm
  have f1 := cnt_free hu hv hc h
  have f2 := cnt_free hv hu hc.symm h.symm
  rw [cnt_both_comm v.1 u.1] at f2
  have hun : 2 * cnt (Both u.1 v.1) ≤
      (toS (fun i => Out u.1 v.1 i ∧ ¬ Only v.1 u.1 (cycSucc i) ∧ ¬ Only v.1 u.1 (cycPred i)) ∪
        toS (fun i => Out v.1 u.1 i ∧ ¬ Only u.1 v.1 (cycSucc i) ∧ ¬ Only u.1 v.1 (cycPred i))).card := by
    refine hs.trans ?_
    rw [← card_toS]
    apply Finset.card_le_card
    intro i hi
    rw [mem_toS] at hi
    rw [Finset.mem_union, mem_toS, mem_toS]
    have j1 := h.noUEV (cycPred i)
    have j2 := h.noVEU (cycPred i)
    rw [cycSucc_cycPred] at j1 j2
    by_cases a1 : Only v.1 u.1 (cycSucc i)
    · exact Or.inr ⟨out_comm.mp hi, fun e => a1.2 e.1, fun e => j1 e hi a1⟩
    · by_cases a2 : Only v.1 u.1 (cycPred i)
      · exact Or.inr ⟨out_comm.mp hi, j2 a2 hi, fun e => a2.2 e.1⟩
      · exact Or.inl ⟨hi, a1, a2⟩
  obtain ⟨S1, h1, S2, h2, c1, c2, hd⟩ := exists_disjoint_pair (s := cnt (Both u.1 v.1)) f1 f2 hun
  have m1 : ∀ i, i ∈ S1 → Out u.1 v.1 i ∧ ¬ Only v.1 u.1 (cycSucc i) ∧ ¬ Only v.1 u.1 (cycPred i) :=
    fun i hi => mem_toS.mp (h1 hi)
  have m2 : ∀ i, i ∈ S2 → Out v.1 u.1 i ∧ ¬ Only u.1 v.1 (cycSucc i) ∧ ¬ Only u.1 v.1 (cycPred i) :=
    fun i hi => mem_toS.mp (h2 hi)
  have k1 : cnt (fun i => Only v.1 u.1 i ∨ i ∈ S1) = cnt (Only v.1 u.1) + cnt (fun i => i ∈ S1) :=
    cnt_or (fun i => Iff.rfl) (fun i h1 h2 => (m1 i h2).1.2 h1.1)
  have k2 : cnt (fun i => Only u.1 v.1 i ∨ i ∈ S2) = cnt (Only u.1 v.1) + cnt (fun i => i ∈ S2) :=
    cnt_or (fun i => Iff.rfl) (fun i h1 h2 => (m2 i h2).1.2 h1.1)
  have a1 := cnt_only_add u.1 v.1
  have a2 := cnt_only_add v.1 u.1
  rw [cnt_both_comm v.1 u.1] at a2
  rw [cnt_mem, c1] at k1
  rw [cnt_mem, c2] at k2
  obtain ⟨w1, hw1⟩ := exists_vertex (k := k) (P := fun i => Only v.1 u.1 i ∨ i ∈ S1) (by
    rintro i (e1 | e1) (e2 | e2)
    · exact hv i e1.1 e2.1
    · have := (m1 _ e2).2.2
      rw [cycPred_cycSucc] at this
      exact this e1
    · exact (m1 _ e1).2.1 e2
    · exact h.noEE i (m1 _ e1).1 (m1 _ e2).1) (by rw [k1, a2, v.2.1])
  obtain ⟨w2, hw2⟩ := exists_vertex (k := k) (P := fun i => Only u.1 v.1 i ∨ i ∈ S2) (by
    rintro i (e1 | e1) (e2 | e2)
    · exact hu i e1.1 e2.1
    · have := (m2 _ e2).2.2
      rw [cycPred_cycSucc] at this
      exact this e1
    · exact (m2 _ e1).2.1 e2
    · exact h.symm.noEE i (m2 _ e1).1 (m2 _ e2).1) (by rw [k2, a1, u.2.1])
  refine edist_le_three (w1 := w1) (w2 := w2) (adj_of_disj hk fun i e1 e2 => ?_) (adj_of_disj hk fun i e1 e2 => ?_)
    (adj_of_disj hk fun i e1 e2 => ?_)
  · rcases hw1 i e2 with e | e
    · exact e.2 e1
    · exact (m1 i e).1.1 e1
  · rcases hw1 i e1 with e | e <;> rcases hw2 i e2 with e' | e'
    · exact e.2 e'.1
    · exact (m2 i e').1.1 e.1
    · exact (m1 i e).1.1 e'.1
    · exact Finset.disjoint_left.mp hd e e'
  · rcases hw2 i e1 with e | e
    · exact e.2 e2
    · exact (m2 i e).1.1 e2

/-! ### Ends, singles and deep letters -/

/-- An *end* of type `U`: a letter of type `U` with a neighbour of type `E`. -/
def End (u v : Finset (Fin N)) (i : Fin N) : Prop := Only u v i ∧ (Out u v (cycSucc i) ∨ Out u v (cycPred i))

/-- A letter of type `U` whose two neighbours have type `E` (a block of one letter). -/
def Single (u v : Finset (Fin N)) (i : Fin N) : Prop := Only u v i ∧ Out u v (cycSucc i) ∧ Out u v (cycPred i)

/-- A letter of type `U` that is not an end and not next to an end of type `V`. -/
def Deep (u v : Finset (Fin N)) (i : Fin N) : Prop :=
  Only u v i ∧ ¬ End u v i ∧ ¬ End v u (cycSucc i) ∧ ¬ End v u (cycPred i)

/-- Two ends are not consecutive. -/
theorem end_end {u v : Finset (Fin N)} (h : AllBad u v) (i : Fin N) : End u v i → ¬ End v u (cycSucc i) := by
  intro h1 h2
  have h3 := h.noEUVE (cycPred i)
  rw [cycSucc_cycPred] at h3
  have h4 : ¬ Out v u i := fun ho => ho.2 h1.1.1
  have h5 : ¬ Out u v (cycSucc i) := fun ho => ho.2 h2.1.1
  unfold End at h1 h2
  rw [cycPred_cycSucc] at h2
  exact h3 (h1.2.resolve_left h5) h1.1 h2.1 (out_comm.mp (h2.2.resolve_right h4))

section Ends

variable {u v : Finset (Fin N)} (hu : CycIndep u) (hv : CycIndep v) (hc : u.card = v.card) (h : AllBad u v)
include hu hv hc h

/-- `|U-ends| = ρ - |U-singles|`. -/
theorem cnt_end : cnt (End u v) + cnt (Single u v) + u.card + v.card = N := by
  have h1 : cnt (End u v) = cnt (fun i => Only u v i ∧ Out u v (cycSucc i)) +
      cnt (fun i => (Only u v i ∧ Out u v (cycPred i)) ∧ ¬ Out u v (cycSucc i)) :=
    cnt_or (fun i => by unfold End; tauto) (fun i h1 h2 => h2.2 h1.2)
  have h2 : cnt (fun i => Only u v i ∧ Out u v (cycPred i)) = cnt (Single u v) +
      cnt (fun i => (Only u v i ∧ Out u v (cycPred i)) ∧ ¬ Out u v (cycSucc i)) :=
    cnt_or (fun i => by unfold Single; tauto) (fun i h1 h2 => h2.2 h1.2.1)
  rw [cnt_pred_and] at h2
  have h3 := inc_add hu hv hc h.noEE
  omega

/-- Letters of type `U` that are not ends but next to an end of type `V`: at most `ρ - 2|V-singles|`. -/
theorem cnt_next : cnt (fun i => (Only u v i ∧ ¬ End u v i) ∧ (End v u (cycSucc i) ∨ End v u (cycPred i))) +
    2 * cnt (Single v u) + u.card + v.card ≤ N := by
  obtain ⟨P1, hP1⟩ : ∃ P : Fin N → Prop, ∀ j, P j ↔ (Only v u j ∧ Out v u (cycSucc j)) ∧ ¬ Out v u (cycPred j) :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ P : Fin N → Prop, ∀ j, P j ↔ (Only v u j ∧ Out v u (cycPred j)) ∧ ¬ Out v u (cycSucc j) :=
    ⟨_, fun _ => Iff.rfl⟩
  have h1 : cnt (fun i => (Only u v i ∧ ¬ End u v i) ∧ (End v u (cycSucc i) ∨ End v u (cycPred i))) ≤
      cnt (fun i => P1 (cycSucc i)) + cnt (fun i => P2 (cycPred i)) := by
    refine cnt_le_or fun i hi => ?_
    obtain ⟨⟨hU, -⟩, hE | hE⟩ := hi
    · refine Or.inl ((hP1 _).mpr ?_)
      unfold End at hE
      rw [cycPred_cycSucc] at hE ⊢
      have : ¬ Out v u i := fun ho => ho.2 hU.1
      exact ⟨⟨hE.1, hE.2.resolve_right this⟩, this⟩
    · refine Or.inr ((hP2 _).mpr ?_)
      unfold End at hE
      rw [cycSucc_cycPred] at hE ⊢
      have : ¬ Out v u i := fun ho => ho.2 hU.1
      exact ⟨⟨hE.1, hE.2.resolve_left this⟩, this⟩
  have s1 := cnt_shift P1
  have s2 := cnt_pred P2
  have h2 : cnt (fun i => Only v u i ∧ Out v u (cycSucc i)) = cnt (Single v u) + cnt P1 :=
    cnt_or (fun i => by rw [hP1]; unfold Single; tauto) (fun i e1 e2 => ((hP1 i).mp e2).2 e1.2.2)
  have h3 : cnt (fun i => Only v u i ∧ Out v u (cycPred i)) = cnt (Single v u) + cnt P2 :=
    cnt_or (fun i => by rw [hP2]; unfold Single; tauto) (fun i e1 e2 => ((hP2 i).mp e2).2 e1.2.1)
  rw [cnt_pred_and] at h3
  have h4 := inc_add hv hu hc.symm h.symm.noEE
  omega

/-- A lower bound for the number of deep letters of type `U`. -/
theorem cnt_deep : cnt (Only u v) + cnt (Single u v) + 2 * cnt (Single v u) + 2 * (u.card + v.card) ≤
    cnt (Deep u v) + 2 * N := by
  have h1 : cnt (Only u v) ≤ cnt (End u v) + cnt (fun i => Only u v i ∧ ¬ End u v i) :=
    cnt_le_or fun i hi => by tauto
  have h2 : cnt (fun i => Only u v i ∧ ¬ End u v i) ≤ cnt (Deep u v) +
      cnt (fun i => (Only u v i ∧ ¬ End u v i) ∧ (End v u (cycSucc i) ∨ End v u (cycPred i))) :=
    cnt_le_or fun i hi => by unfold Deep; tauto
  have h3 := cnt_end hu hv hc h
  have h4 := cnt_next hu hv hc h
  omega

/-- The stable set `S` of `k - s` letters in the proof of Lemma 5.4 (3). -/
theorem exists_letters (hK : cnt (Only u v) + 2 * (u.card + v.card) ≤ 2 * N) :
    ∃ S : Finset (Fin N), (∀ i ∈ S, Only u v i ∨ Only v u i) ∧ (∀ i ∈ S, cycSucc i ∉ S) ∧ S.card = cnt (Only u v) ∧
      cnt (fun i => End u v i ∨ (Only u v i ∧ i ∈ S)) + u.card + v.card ≤ N ∧
      cnt (fun i => End v u i ∨ (Only v u i ∧ i ∈ S)) + u.card + v.card ≤ N := by
  classical
  have e1 := cnt_end hu hv hc h
  have e2 := cnt_end hv hu hc.symm h.symm
  have d1 := cnt_deep hu hv hc h
  have d2 := cnt_deep hv hu hc.symm h.symm
  have o1 := cnt_only_add u v
  have o2 := cnt_only_add v u
  rw [cnt_both_comm v u] at o2
  have hen : cnt (fun i => End u v i ∨ End v u i) = cnt (End u v) + cnt (End v u) :=
    cnt_or (fun i => Iff.rfl) (fun i h1 h2 => h1.1.2 h2.1.1)
  have hst : ∀ i, (End u v i ∨ End v u i) → ¬ (End u v (cycSucc i) ∨ End v u (cycSucc i)) := by
    rintro i (h1 | h1) (h2 | h2)
    · exact hu i h1.1.1 h2.1.1
    · exact end_end h i h1 h2
    · exact end_end h.symm i h1 h2
    · exact hv i h1.1.1 h2.1.1
  by_cases hsmall : cnt (Only u v) ≤ cnt (fun i => End u v i ∨ End v u i)
  · obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq (s := toS (fun i => End u v i ∨ End v u i)) hsmall
    have hm : ∀ i ∈ S, End u v i ∨ End v u i := fun i hi => mem_toS.mp (hS hi)
    refine ⟨S, fun i hi => (hm i hi).imp (fun h => h.1) (fun h => h.1), fun i hi hi' => hst i (hm i hi) (hm _ hi'),
      hSc, ?_, ?_⟩
    · have : cnt (fun i => End u v i ∨ (Only u v i ∧ i ∈ S)) ≤ cnt (End u v) := cnt_mono fun i hi => by
        rcases hi with hi | hi
        · exact hi
        · rcases hm i hi.2 with h' | h'
          · exact h'
          · exact absurd h'.1.1 hi.1.2
      omega
    · have : cnt (fun i => End v u i ∨ (Only v u i ∧ i ∈ S)) ≤ cnt (End v u) := cnt_mono fun i hi => by
        rcases hi with hi | hi
        · exact hi
        · rcases hm i hi.2 with h' | h'
          · exact absurd h'.1.1 hi.1.2
          · exact h'
      omega
  · obtain ⟨mu, mv, hm1, hm2, hm3, hm4⟩ : ∃ mu mv : ℕ, mu ≤ cnt (Single u v) ∧ mv ≤ cnt (Single v u) ∧
        cnt (fun i => End u v i ∨ End v u i) + mu + mv = cnt (Only u v) ∧ (mv = 0 ∨ mu = cnt (Single u v)) := by
      by_cases hx : cnt (Only u v) - cnt (fun i => End u v i ∨ End v u i) ≤ cnt (Single u v)
      · exact ⟨_, 0, hx, by omega, by omega, Or.inl rfl⟩
      · exact ⟨cnt (Single u v), cnt (Only u v) - cnt (fun i => End u v i ∨ End v u i) - cnt (Single u v), le_rfl,
          by omega, by omega, Or.inr rfl⟩
    obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq (s := toS (Deep u v)) (n := mu) (by rw [card_toS]; omega)
    have hA' : ∀ i ∈ A, Deep u v i := fun i hi => mem_toS.mp (hA hi)
    have hD : cnt (Deep v u) ≤ cnt (fun i => Deep v u i ∧ cycSucc i ∉ A ∧ cycPred i ∉ A) + 2 * mu := by
      have t1 : cnt (Deep v u) ≤ cnt (fun i => Deep v u i ∧ cycSucc i ∉ A ∧ cycPred i ∉ A) +
          cnt (fun i => cycSucc i ∈ A ∨ cycPred i ∈ A) := cnt_le_or fun i hi => by tauto
      have t2 : cnt (fun i => cycSucc i ∈ A ∨ cycPred i ∈ A) ≤ cnt (fun i => cycSucc i ∈ A) +
          cnt (fun i => cycPred i ∈ A) := cnt_le_or fun i hi => hi
      have t3 := cnt_shift (fun i => i ∈ A)
      have t4 := cnt_pred (fun i => i ∈ A)
      have t5 := cnt_mem A
      omega
    obtain ⟨A2, hA2, hA2c⟩ := Finset.exists_subset_card_eq
      (s := toS (fun i => Deep v u i ∧ cycSucc i ∉ A ∧ cycPred i ∉ A)) (n := mv) (by rw [card_toS]; omega)
    have hA2' : ∀ i ∈ A2, Deep v u i ∧ cycSucc i ∉ A ∧ cycPred i ∉ A := fun i hi => mem_toS.mp (hA2 hi)
    refine ⟨toS (fun i => (End u v i ∨ End v u i) ∨ (i ∈ A ∨ i ∈ A2)), fun i hi => ?_, fun i hi hi' => ?_, ?_, ?_, ?_⟩
    · rcases mem_toS.mp hi with (h' | h') | (h' | h')
      · exact Or.inl h'.1
      · exact Or.inr h'.1
      · exact Or.inl (hA' i h').1
      · exact Or.inr (hA2' i h').1.1
    · rw [mem_toS] at hi hi'
      rcases hi with hi | (hi | hi) <;> rcases hi' with hi' | (hi' | hi')
      · exact hst i hi hi'
      · have := (hA' _ hi').2.2.2
        rw [cycPred_cycSucc] at this
        rcases hi with hi | hi
        · exact hu i hi.1.1 (hA' _ hi').1.1
        · exact this hi
      · have := (hA2' _ hi').1.2.2.2
        rw [cycPred_cycSucc] at this
        rcases hi with hi | hi
        · exact this hi
        · exact hv i hi.1.1 (hA2' _ hi').1.1.1
      · rcases hi' with hi' | hi'
        · exact hu i (hA' i hi).1.1 hi'.1.1
        · exact (hA' i hi).2.2.1 hi'
      · exact hu i (hA' i hi).1.1 (hA' _ hi').1.1
      · have := (hA2' _ hi').2.2
        rw [cycPred_cycSucc] at this
        exact this hi
      · rcases hi' with hi' | hi'
        · exact (hA2' i hi).1.2.2.1 hi'
        · exact hv i (hA2' i hi).1.1.1 hi'.1.1
      · exact (hA2' i hi).2.1 hi'
      · exact hv i (hA2' i hi).1.1.1 (hA2' _ hi').1.1.1
    · rw [card_toS]
      have t1 : cnt (fun i => (End u v i ∨ End v u i) ∨ (i ∈ A ∨ i ∈ A2)) =
          cnt (fun i => End u v i ∨ End v u i) + cnt (fun i => i ∈ A ∨ i ∈ A2) := by
        refine cnt_or (fun i => Iff.rfl) (fun i h1 h2 => ?_)
        rcases h2 with h2 | h2
        · rcases h1 with h1 | h1
          · exact (hA' i h2).2.1 h1
          · exact (hA' i h2).1.2 h1.1.1
        · rcases h1 with h1 | h1
          · exact (hA2' i h2).1.1.2 h1.1.1
          · exact (hA2' i h2).1.2.1 h1
      have t2 : cnt (fun i => i ∈ A ∨ i ∈ A2) = cnt (fun i => i ∈ A) + cnt (fun i => i ∈ A2) :=
        cnt_or (fun i => Iff.rfl) (fun i h1 h2 => (hA' i h1).1.2 (hA2' i h2).1.1.1)
      rw [cnt_mem, cnt_mem] at t2
      omega
    · have : cnt (fun i => End u v i ∨ (Only u v i ∧ i ∈ toS (fun i => (End u v i ∨ End v u i) ∨ (i ∈ A ∨ i ∈ A2)))) ≤
          cnt (End u v) + cnt (fun i => i ∈ A) := by
        refine cnt_le_or fun i hi => ?_
        rcases hi with hi | ⟨hi, hi'⟩
        · exact Or.inl hi
        · rcases mem_toS.mp hi' with (h' | h') | (h' | h')
          · exact Or.inl h'
          · exact absurd h'.1.1 hi.2
          · exact Or.inr h'
          · exact absurd (hA2' i h').1.1.1 hi.2
      rw [cnt_mem] at this
      omega
    · have : cnt (fun i => End v u i ∨ (Only v u i ∧ i ∈ toS (fun i => (End u v i ∨ End v u i) ∨ (i ∈ A ∨ i ∈ A2)))) ≤
          cnt (End v u) + cnt (fun i => i ∈ A2) := by
        refine cnt_le_or fun i hi => ?_
        rcases hi with hi | ⟨hi, hi'⟩
        · exact Or.inl hi
        · rcases mem_toS.mp hi' with (h' | h') | (h' | h')
          · exact absurd h'.1.1 hi.2
          · exact Or.inl h'
          · exact absurd (hA' i h').1.1 hi.2
          · exact Or.inr h'
      rw [cnt_mem] at this
      omega

end Ends

/-- Lemma 5.4 (3): if `k - s ≤ 2ρ`, then `d(u,v) ≤ 4`. -/
theorem near4 {k : ℕ} (hk : 1 ≤ k) {u v : SGVert N k} (h : AllBad u.1 v.1)
    (hK : cnt (Only u.1 v.1) + 2 * (u.1.card + v.1.card) ≤ 2 * N) : (SG N k).edist u v ≤ 4 := by
  have hu := u.2.2
  have hv := v.2.2
  have hc : u.1.card = v.1.card := u.2.1.trans v.2.1.symm
  obtain ⟨S, m, st, cS, c1, c2⟩ := exists_letters hu hv hc h hK
  have o1 := cnt_only_add u.1 v.1
  have o2 := cnt_only_add v.1 u.1
  rw [cnt_both_comm v.1 u.1] at o2
  have oE := cnt_out u.1 v.1
  have p1 : cnt (fun i => Out u.1 v.1 i ∨ (Only v.1 u.1 i ∧ ¬ (End v.1 u.1 i ∨ i ∈ S))) =
      cnt (Out u.1 v.1) + cnt (fun i => Only v.1 u.1 i ∧ ¬ (End v.1 u.1 i ∨ i ∈ S)) :=
    cnt_or (fun i => Iff.rfl) (fun i h1 h2 => h1.2 h2.1.1)
  have p2 : cnt (Only v.1 u.1) = cnt (fun i => End v.1 u.1 i ∨ (Only v.1 u.1 i ∧ i ∈ S)) +
      cnt (fun i => Only v.1 u.1 i ∧ ¬ (End v.1 u.1 i ∨ i ∈ S)) :=
    cnt_or (fun i => by have : End v.1 u.1 i → Only v.1 u.1 i := fun h => h.1
                        tauto) (fun i h1 h2 => by tauto)
  have p3 : cnt (fun i => Out u.1 v.1 i ∨ (Only u.1 v.1 i ∧ ¬ (End u.1 v.1 i ∨ i ∈ S))) =
      cnt (Out u.1 v.1) + cnt (fun i => Only u.1 v.1 i ∧ ¬ (End u.1 v.1 i ∨ i ∈ S)) :=
    cnt_or (fun i => Iff.rfl) (fun i h1 h2 => h1.1 h2.1.1)
  have p4 : cnt (Only u.1 v.1) = cnt (fun i => End u.1 v.1 i ∨ (Only u.1 v.1 i ∧ i ∈ S)) +
      cnt (fun i => Only u.1 v.1 i ∧ ¬ (End u.1 v.1 i ∨ i ∈ S)) :=
    cnt_or (fun i => by have : End u.1 v.1 i → Only u.1 v.1 i := fun h => h.1
                        tauto) (fun i h1 h2 => by tauto)
  have p5 : cnt (fun i => Both u.1 v.1 i ∨ i ∈ S) = cnt (Both u.1 v.1) + cnt (fun i => i ∈ S) :=
    cnt_or (fun i => Iff.rfl) (fun i h1 h2 => (m i h2).elim (fun h' => h'.2 h1.2) (fun h' => h'.2 h1.1))
  rw [cnt_mem, cS] at p5
  have hcu := u.2.1
  have hcv := v.2.1
  obtain ⟨w1, hw1⟩ := exists_vertex (k := k)
    (P := fun i => Out u.1 v.1 i ∨ (Only v.1 u.1 i ∧ ¬ (End v.1 u.1 i ∨ i ∈ S))) (by
    rintro i (e1 | e1) (e2 | e2)
    · exact h.noEE i e1 e2
    · refine e2.2 (Or.inl ⟨e2.1, Or.inr ?_⟩)
      rw [cycPred_cycSucc]
      exact out_comm.mp e1
    · exact e1.2 (Or.inl ⟨e1.1, Or.inl (out_comm.mp e2)⟩)
    · exact hv i e1.1.1 e2.1.1) (by omega)
  obtain ⟨w2, hw2⟩ := exists_vertex (k := k) (P := fun i => Both u.1 v.1 i ∨ i ∈ S) (by
    rintro i (e1 | e1) (e2 | e2)
    · exact hu i e1.1 e2.1
    · exact (m _ e2).elim (fun h' => hu i e1.1 h'.1) (fun h' => hv i e1.2 h'.1)
    · exact (m _ e1).elim (fun h' => hu i h'.1 e2.1) (fun h' => hv i h'.1 e2.2)
    · exact st i e1 e2) (by omega)
  obtain ⟨w3, hw3⟩ := exists_vertex (k := k)
    (P := fun i => Out u.1 v.1 i ∨ (Only u.1 v.1 i ∧ ¬ (End u.1 v.1 i ∨ i ∈ S))) (by
    rintro i (e1 | e1) (e2 | e2)
    · exact h.noEE i e1 e2
    · refine e2.2 (Or.inl ⟨e2.1, Or.inr ?_⟩)
      rw [cycPred_cycSucc]
      exact e1
    · exact e1.2 (Or.inl ⟨e1.1, Or.inl e2⟩)
    · exact hu i e1.1.1 e2.1.1) (by omega)
  refine edist_le_four (w1 := w1) (w2 := w2) (w3 := w3) (adj_of_disj hk fun i e1 e2 => ?_)
    (adj_of_disj hk fun i e1 e2 => ?_) (adj_of_disj hk fun i e1 e2 => ?_) (adj_of_disj hk fun i e1 e2 => ?_)
  · rcases hw1 i e2 with e | e
    · exact e.1 e1
    · exact e.1.2 e1
  · rcases hw1 i e1 with e | e <;> rcases hw2 i e2 with e' | e'
    · exact e.1 e'.1
    · exact (m i e').elim (fun h' => e.1 h'.1) (fun h' => e.2 h'.1)
    · exact e.1.2 e'.1
    · exact e.2 (Or.inr e')
  · rcases hw2 i e1 with e' | e' <;> rcases hw3 i e2 with e | e
    · exact e.1 e'.1
    · exact e.1.2 e'.2
    · exact (m i e').elim (fun h' => e.1 h'.1) (fun h' => e.2 h'.1)
    · exact e.2 (Or.inr e')
  · rcases hw3 i e1 with e | e
    · exact e.2 e2
    · exact e.1.2 e2

end SGDiam.Mono
