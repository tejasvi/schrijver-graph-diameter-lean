import SGDiam.Mono.Near

/-!
# Lower bounds for the diameter by counting

Let `u, v` be vertices of `SG(n,k)`, `n = 2k + r`, `r ≥ 1`, that share `s` elements, `1 ≤ s < k`. They are not
adjacent. If `r + s < k` they have no common neighbour, since it would lie in the complement of `u ∪ v`, which has
`r + s` elements. If `s > r` there is no walk of length `3`: its two inner vertices are disjoint and avoid `u ∩ v`, so
`2k ≤ n - s`. With `s = 1` this gives `D(SG(n,k)) ≥ 3` for `r ≤ k - 2`, and with `s = r + 1` it gives `D(SG(n,k)) ≥ 4`
for `k ≥ 2r + 2`. The note takes these two bounds from its Proposition 4.1 (`SGDiam.Mono.Prop41` proves that
proposition by the same kind of counting).
-/

namespace SGDiam.Mono

open SGCrit

/-- The vertex `{0, 2, …, 2s - 2} ∪ {2s + 1, 2s + 3, …, 2k - 1}` of `SG(n,k)`, `n ≥ 2k + 1`. -/
theorem exists_fam {n k : ℕ} (hn : 2 * k + 1 ≤ n) (s : ℕ) : ∃ v : SGVert n k, ∀ i : Fin n,
    i ∈ v.1 ↔ ∃ j, j < k ∧ ((j < s ∧ i.val = 2 * j) ∨ (s ≤ j ∧ i.val = 2 * j + 1)) := by
  classical
  let f : Fin k → Fin n := fun j => ⟨if j.val < s then 2 * j.val else 2 * j.val + 1, by
    have := j.isLt
    split_ifs <;> omega⟩
  have hf : ∀ j : Fin k, (j.val < s ∧ (f j).val = 2 * j.val) ∨ (s ≤ j.val ∧ (f j).val = 2 * j.val + 1) := by
    intro j
    show (j.val < s ∧ (if j.val < s then 2 * j.val else 2 * j.val + 1) = 2 * j.val) ∨
      (s ≤ j.val ∧ (if j.val < s then 2 * j.val else 2 * j.val + 1) = 2 * j.val + 1)
    split_ifs with h
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr ⟨by omega, rfl⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have h1 := hf a
    have h2 := hf b
    have h3 : (f a).val = (f b).val := congrArg Fin.val hab
    exact Fin.ext (by omega)
  have hmem : ∀ i : Fin n, i ∈ Finset.univ.image f ↔
      ∃ j, j < k ∧ ((j < s ∧ i.val = 2 * j) ∨ (s ≤ j ∧ i.val = 2 * j + 1)) := by
    intro i
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, -, rfl⟩
      exact ⟨j.val, j.isLt, hf j⟩
    · rintro ⟨j, hj, h⟩
      refine ⟨⟨j, hj⟩, Finset.mem_univ _, Fin.ext ?_⟩
      have h1 := hf ⟨j, hj⟩
      have h2 : (⟨j, hj⟩ : Fin k).val = j := rfl
      rw [h2] at h1
      omega
  refine ⟨⟨Finset.univ.image f, ?_, ?_⟩, hmem⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro i hi hi'
    obtain ⟨j, hj, h1⟩ := (hmem i).mp hi
    obtain ⟨j', hj', h2⟩ := (hmem _).mp hi'
    have hil := i.isLt
    by_cases hlt : i.val + 1 < n
    · rw [cycSucc_val_of_lt hlt] at h2
      omega
    · omega

/-- Two vertices of `SG(n,k)` sharing exactly `s` elements, for `s ≤ k`, `n ≥ 2k + 1`. -/
theorem exists_pair {n k s : ℕ} (hn : 2 * k + 1 ≤ n) (hs : s ≤ k) :
    ∃ u v : SGVert n k, cnt (Both u.1 v.1) = s := by
  classical
  obtain ⟨u, hu⟩ := exists_fam hn k
  obtain ⟨v, hv⟩ := exists_fam hn s
  refine ⟨u, v, ?_⟩
  let f : Fin s → Fin n := fun j => ⟨2 * j.val, by
    have := j.isLt
    omega⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have h3 : 2 * a.val = 2 * b.val := congrArg Fin.val hab
    exact Fin.ext (by omega)
  have h1 : cnt (Both u.1 v.1) = cnt (fun i => i ∈ Finset.univ.image f) := by
    refine cnt_congr fun i => ?_
    rw [Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨j, hj, h1'⟩ := (hu i).mp h1
      obtain ⟨j', hj', h2'⟩ := (hv i).mp h2
      exact ⟨⟨j, by omega⟩, Finset.mem_univ _, Fin.ext (show 2 * j = i.val by omega)⟩
    · rintro ⟨j, -, rfl⟩
      have hj := j.isLt
      exact ⟨(hu _).mpr ⟨j.val, by omega, Or.inl ⟨by omega, rfl⟩⟩, (hv _).mpr ⟨j.val, by omega, Or.inl ⟨hj, rfl⟩⟩⟩
  rw [h1, cnt_mem, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

theorem walk_cases {α : Type*} {G : SimpleGraph α} {u v : α} (p : G.Walk u v) (h : p.length ≤ 3) :
    (p.length = 0 ∧ u = v) ∨ (p.length = 1 ∧ G.Adj u v) ∨ (p.length = 2 ∧ ∃ w, G.Adj u w ∧ G.Adj w v) ∨
      (p.length = 3 ∧ ∃ w w', G.Adj u w ∧ G.Adj w w' ∧ G.Adj w' v) := by
  cases p with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons h1 p =>
    cases p with
    | nil => exact Or.inr (Or.inl ⟨rfl, h1⟩)
    | cons h2 p =>
      cases p with
      | nil => exact Or.inr (Or.inr (Or.inl ⟨rfl, _, h1, h2⟩))
      | cons h3 p =>
        cases p with
        | nil => exact Or.inr (Or.inr (Or.inr ⟨rfl, _, _, h1, h2, h3⟩))
        | cons h4 p =>
          rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons,
            SimpleGraph.Walk.length_cons] at h
          omega

section Excluded

variable {n k : ℕ} {u v : SGVert n k}

theorem cnt_both_of_adj (h : (SG n k).Adj u v) : cnt (Both u.1 v.1) = 0 := by
  have h1 : cnt (Both u.1 v.1) = cnt (fun i => i ∈ (∅ : Finset (Fin n))) :=
    cnt_congr fun i =>
      ⟨fun e => absurd e.2 (Finset.disjoint_left.mp h.2 e.1), fun e => absurd e (Finset.notMem_empty i)⟩
  rw [h1, cnt_mem, Finset.card_empty]

theorem cnt_both_self (u : SGVert n k) : cnt (Both u.1 u.1) = k := by
  have h1 : cnt (Both u.1 u.1) = cnt (fun i => i ∈ u.1) := cnt_congr fun i => and_self_iff
  rw [h1, cnt_mem]
  exact u.2.1

/-- A common neighbour lies in the complement of `u ∪ v`. -/
theorem common_le {w : SGVert n k} (h1 : (SG n k).Adj u w) (h2 : (SG n k).Adj w v) :
    3 * k ≤ n + cnt (Both u.1 v.1) := by
  have h3 : cnt (fun i => i ∈ w.1) ≤ cnt (Out u.1 v.1) := cnt_mono fun i hi =>
    ⟨fun e => Finset.disjoint_left.mp h1.2 e hi, fun e => Finset.disjoint_left.mp h2.2 hi e⟩
  have h4 := cnt_out u.1 v.1
  have h5 := u.2.1
  have h6 := v.2.1
  have h7 := w.2.1
  rw [cnt_mem] at h3
  omega

/-- The two inner vertices of a walk of length `3` are disjoint and avoid `u ∩ v`. -/
theorem inner_le {w w' : SGVert n k} (h1 : (SG n k).Adj u w) (h2 : (SG n k).Adj w w') (h3 : (SG n k).Adj w' v) :
    2 * k + cnt (Both u.1 v.1) ≤ n := by
  have t1 : cnt (fun i => i ∈ w.1 ∨ i ∈ w'.1) = cnt (fun i => i ∈ w.1) + cnt (fun i => i ∈ w'.1) :=
    cnt_or (fun _ => Iff.rfl) (fun i e1 e2 => Finset.disjoint_left.mp h2.2 e1 e2)
  have t2 : cnt (fun _ : Fin n => True) = cnt (Both u.1 v.1) + cnt (fun i => ¬ Both u.1 v.1 i) :=
    cnt_or (fun i => by tauto) (fun i e1 e2 => e2 e1)
  have t3 : cnt (fun i => i ∈ w.1 ∨ i ∈ w'.1) ≤ cnt (fun i => ¬ Both u.1 v.1 i) := cnt_mono fun i hi hb =>
    hi.elim (fun e => Finset.disjoint_left.mp h1.2 hb.1 e) (fun e => Finset.disjoint_left.mp h3.2 e hb.2)
  have h7 := w.2.1
  have h8 := w'.2.1
  rw [cnt_mem, cnt_mem] at t1
  rw [cnt_true] at t2
  omega

end Excluded

/-- A bound `edist ≤ m` gives a walk of length at most `m`. -/
theorem exists_short {n k m : ℕ} {u v : SGVert n k} (h : (SG n k).edist u v ≤ (m : ℕ∞)) :
    ∃ p : (SG n k).Walk u v, p.length ≤ m := by
  have hne : (SG n k).edist u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top m) h
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
  refine ⟨p, ?_⟩
  rw [← hp] at h
  exact_mod_cast h

theorem two_le_ediam {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) : 2 ≤ (SG n k).ediam := by
  obtain ⟨u, v, hs⟩ := exists_pair (s := 1) hn (by omega)
  refine le_trans ?_ (SimpleGraph.edist_le_ediam (u := u) (v := v))
  by_contra hlt
  have h1 : (SG n k).edist u v ≤ ((1 : ℕ) : ℕ∞) := by
    have := Order.le_of_lt_add_one (show (SG n k).edist u v < 1 + 1 by rw [one_add_one_eq_two]; exact not_le.mp hlt)
    exact_mod_cast this
  obtain ⟨p, hp⟩ := exists_short h1
  rcases walk_cases p (by omega) with ⟨-, e⟩ | ⟨-, e⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · subst e
    have := cnt_both_self u
    omega
  · have := cnt_both_of_adj e
    omega
  · omega
  · omega

/-- `D(SG(2k+r,k)) ≥ 3` for `r ≤ k - 2` (and `r ≥ 1`). -/
theorem three_le_ediam {n k : ℕ} (hn : 2 * k + 1 ≤ n) (h : n + 1 < 3 * k) : 3 ≤ (SG n k).ediam := by
  obtain ⟨u, v, hs⟩ := exists_pair (s := 1) hn (by omega)
  refine le_trans ?_ (SimpleGraph.edist_le_ediam (u := u) (v := v))
  by_contra hlt
  have h1 : (SG n k).edist u v ≤ ((2 : ℕ) : ℕ∞) := by
    have := Order.le_of_lt_add_one (show (SG n k).edist u v < 2 + 1 by rw [two_add_one_eq_three]; exact not_le.mp hlt)
    exact_mod_cast this
  obtain ⟨p, hp⟩ := exists_short h1
  rcases walk_cases p (by omega) with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, w, e1, e2⟩ | ⟨h, -⟩
  · subst e
    have := cnt_both_self u
    omega
  · have := cnt_both_of_adj e
    omega
  · have := common_le e1 e2
    omega
  · omega

/-- `D(SG(2k+r,k)) ≥ 4` for `k ≥ 2r + 2` (and `r ≥ 1`). -/
theorem four_le_ediam {n k : ℕ} (hn : 2 * k + 1 ≤ n) (h : 2 * n + 2 ≤ 5 * k) : 4 ≤ (SG n k).ediam := by
  obtain ⟨u, v, hs⟩ := exists_pair (s := n - 2 * k + 1) hn (by omega)
  refine le_trans ?_ (SimpleGraph.edist_le_ediam (u := u) (v := v))
  by_contra hlt
  have h1 : (SG n k).edist u v ≤ ((3 : ℕ) : ℕ∞) := by
    have := Order.le_of_lt_add_one (show (SG n k).edist u v < 3 + 1 by rw [three_add_one_eq_four]; exact not_le.mp hlt)
    exact_mod_cast this
  obtain ⟨p, hp⟩ := exists_short h1
  rcases walk_cases p hp with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, w, e1, e2⟩ | ⟨-, w, w', e1, e2, e3⟩
  · subst e
    have := cnt_both_self u
    omega
  · have := cnt_both_of_adj e
    omega
  · have := common_le e1 e2
    omega
  · have := inner_le e1 e2 e3
    omega

end SGDiam.Mono
