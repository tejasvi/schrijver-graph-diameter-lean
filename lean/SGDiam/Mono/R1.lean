import SGDiam.Mono.Conn
import SGDiam.R3.Model

/-!
# `SG(2k+1,k)` is a cycle of length `2k + 1`, and `D(SG(2k+1,k)) = k`

A vertex has exactly one free edge (`free_card`) and is determined by it (`eq_of_free`), and the free edge of a
neighbour is the next or the previous one (`free_step`). Conversely, a vertex whose free edge is the next one is the
rotation by one position (`free_rot`, `eq_of_free`), which is a neighbour (`adj_rot_one`). So the free edge identifies
the graph with the cycle (`r1_cycle`). Hence a walk of length `L` moves the free edge by at most `L` positions, and a
vertex and its rotation by `k` positions are at distance at least `k` (`r1_lower`). For the upper bound, every vertex
is adjacent to its rotation by one position, and every vertex is a rotation of every other one by at most `k`
positions in one of the two directions (`r1_upper`).
-/

namespace SGDiam.Mono

open SGCrit

/-- The edge `{i, i + 1}` of the cycle is free for `u`. -/
def Fr {n : ℕ} (u : Finset (Fin n)) (i : Fin n) : Prop := i ∉ u ∧ cycSucc i ∉ u

section

variable {k : ℕ}

theorem free_card (u : SGVert (2 * k + 1) k) : cnt (Fr u.1) = 1 := by
  classical
  have h := R3.card_free u.2.2
  have h1 : cnt (Fr u.1) = (Finset.univ.filter (fun i => i ∉ u.1 ∧ cycSucc i ∉ u.1)).card := by
    unfold cnt Fr
    congr
  have h2 := u.2.1
  omega

theorem free_unique (u : SGVert (2 * k + 1) k) {i j : Fin (2 * k + 1)} (hi : Fr u.1 i) (hj : Fr u.1 j) : i = j := by
  have h := free_card u
  rw [← card_toS] at h
  exact Finset.card_le_one.mp h.le i (mem_toS.mpr hi) j (mem_toS.mpr hj)

theorem exists_free (u : SGVert (2 * k + 1) k) : ∃ i, Fr u.1 i := by
  have h := free_card u
  rw [← card_toS] at h
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (toS (Fr u.1)).card)
  exact ⟨i, mem_toS.mp hi⟩

theorem cycSucc_ne (hk : 1 ≤ k) (i : Fin (2 * k + 1)) : cycSucc i ≠ i := by
  intro h
  have h1 : (cycSucc i).val = i.val := congrArg Fin.val h
  have hi := i.isLt
  by_cases h2 : i.val + 1 < 2 * k + 1
  · rw [cycSucc_val_of_lt h2] at h1
    omega
  · rw [cycSucc_val_of_eq (by omega)] at h1
    omega

/-- The free edge of a neighbour is the next or the previous one. -/
theorem free_step (hk : 1 ≤ k) {u v : SGVert (2 * k + 1) k} (h : (SG (2 * k + 1) k).Adj u v) {i : Fin (2 * k + 1)}
    (hi : Fr u.1 i) : Fr v.1 (cycSucc i) ∨ Fr v.1 (cycPred i) := by
  have hd : ∀ x, x ∈ u.1 → x ∉ v.1 := fun x hx => Finset.disjoint_left.mp h.2 hx
  by_cases h1 : i ∈ v.1
  · left
    refine ⟨v.2.2 i h1, fun h2 => ?_⟩
    have h3 : Fr u.1 (cycSucc i) := ⟨hi.2, fun e => hd _ e h2⟩
    exact cycSucc_ne hk i (free_unique u h3 hi)
  · right
    refine ⟨fun h2 => ?_, by rw [cycSucc_cycPred]; exact h1⟩
    have h3 : Fr u.1 (cycPred i) := ⟨fun e => hd _ e h2, by rw [cycSucc_cycPred]; exact hi.1⟩
    have h4 := free_unique u h3 hi
    have h5 := cycSucc_ne hk (cycPred i)
    rw [cycSucc_cycPred] at h5
    exact h5 h4.symm

/-- A walk of length `L` moves the free edge by `x` steps forward and `y` steps back with `x + y = L`. -/
theorem free_walk (hk : 1 ≤ k) {u v : SGVert (2 * k + 1) k} (p : (SG (2 * k + 1) k).Walk u v) :
    ∀ {i j : Fin (2 * k + 1)}, Fr u.1 i → Fr v.1 j →
      ∃ x y : ℕ, x + y = p.length ∧ (i.val + x) % (2 * k + 1) = (j.val + y) % (2 * k + 1) := by
  induction p with
  | nil =>
    intro i j hi hj
    exact ⟨0, 0, rfl, by rw [free_unique _ hi hj]⟩
  | cons h p ih =>
    intro i j hi hj
    rcases free_step hk h hi with h1 | h1
    · obtain ⟨x, y, hxy, he⟩ := ih h1 hj
      refine ⟨x + 1, y, by rw [SimpleGraph.Walk.length_cons]; omega, ?_⟩
      rw [cycSucc_val, Nat.mod_add_mod] at he
      rw [← he, show i.val + (x + 1) = i.val + 1 + x by omega]
    · obtain ⟨x, y, hxy, he⟩ := ih h1 hj
      refine ⟨x, y + 1, by rw [SimpleGraph.Walk.length_cons]; omega, ?_⟩
      have h2 : i.val = ((cycPred i).val + 1) % (2 * k + 1) := by rw [← cycSucc_val, cycSucc_cycPred]
      rw [h2, Nat.mod_add_mod, show (cycPred i).val + 1 + x = (cycPred i).val + x + 1 by omega, Nat.add_mod, he,
        ← Nat.add_mod, Nat.add_assoc]

/-- **`D(SG(2k+1,k)) ≥ k`.** -/
theorem r1_lower (hk : 1 ≤ k) : (k : ℕ∞) ≤ (SG (2 * k + 1) k).ediam := by
  obtain ⟨u, -⟩ := exists_fam (n := 2 * k + 1) (k := k) le_rfl k
  obtain ⟨i, hi⟩ := exists_free u
  have hil := i.isLt
  have hj : Fr (rotV k u).1 (rot k i) := by
    unfold Fr
    rw [← rot_cycSucc, rotV_val, rot_mem_rotSet, rot_mem_rotSet]
    exact hi
  refine le_trans ?_ (SimpleGraph.edist_le_ediam (u := u) (v := rotV k u))
  by_contra hlt
  have hlt' := not_le.mp hlt
  have hne : (SG (2 * k + 1) k).edist u (rotV k u) ≠ ⊤ := ne_top_of_lt hlt'
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
  rw [← hp] at hlt'
  have hl : p.length < k := by exact_mod_cast hlt'
  obtain ⟨x, y, hxy, he⟩ := free_walk hk p hi hj
  rw [rot_val, Nat.mod_add_mod] at he
  -- `i + x ≡ i + k + y` modulo `2k + 1` with `x + y < k` is impossible
  have h1 : (i.val + x) % (2 * k + 1) = i.val + x ∨ (i.val + x) % (2 * k + 1) + (2 * k + 1) = i.val + x := by
    by_cases h : i.val + x < 2 * k + 1
    · exact Or.inl (Nat.mod_eq_of_lt h)
    · right
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have h2 : (i.val + k + y) % (2 * k + 1) = i.val + k + y ∨
      (i.val + k + y) % (2 * k + 1) + (2 * k + 1) = i.val + k + y := by
    by_cases h : i.val + k + y < 2 * k + 1
    · exact Or.inl (Nat.mod_eq_of_lt h)
    · right
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  rw [he] at h1
  omega

/-- A vertex is determined by its free edge. -/
theorem eq_of_free {u v : SGVert (2 * k + 1) k} {i : Fin (2 * k + 1)} (hu : Fr u.1 i) (hv : Fr v.1 i) : u = v := by
  have key : ∀ t : ℕ, cycSucc^[t] i ∈ u.1 ↔ cycSucc^[t] i ∈ v.1 := by
    intro t
    induction t with
    | zero => exact ⟨fun e => absurd e hu.1, fun e => absurd e hv.1⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      by_cases hx : cycSucc^[t] i = i
      · rw [hx]
        exact ⟨fun e => absurd e hu.2, fun e => absurd e hv.2⟩
      · have step : ∀ w : SGVert (2 * k + 1) k, Fr w.1 i →
            (cycSucc (cycSucc^[t] i) ∈ w.1 ↔ ¬ cycSucc^[t] i ∈ w.1) := by
          intro w hw
          constructor
          · exact fun e e' => w.2.2 _ e' e
          · intro e
            by_contra e'
            exact hx (free_unique w ⟨e, e'⟩ hw)
        rw [step u hu, step v hv, ih]
  apply Subtype.ext
  ext x
  obtain ⟨t, ht⟩ := exists_iter i x
  rw [← ht]
  exact key t

/-- A vertex and its rotation by `t` positions are at distance at most `t`. -/
theorem edist_rot_le (hk : 1 ≤ k) (u : SGVert (2 * k + 1) k) (t : ℕ) :
    (SG (2 * k + 1) k).edist u (rotV t u) ≤ (t : ℕ∞) := by
  induction t with
  | zero =>
    have h : rotV 0 u = u := by
      apply Subtype.ext
      ext x
      rw [rotV_val, mem_rotSet]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have : rot 0 y = y := Fin.ext (by rw [rot_val, Nat.add_zero, Nat.mod_eq_of_lt y.isLt])
        rw [this]
        exact hy
      · intro hx
        exact ⟨x, hx, Fin.ext (by rw [rot_val, Nat.add_zero, Nat.mod_eq_of_lt x.isLt])⟩
    rw [h, SimpleGraph.edist_self]
    exact zero_le
  | succ t ih =>
    have h : rotV (t + 1) u = rotV 1 (rotV t u) := by
      apply Subtype.ext
      ext x
      rw [rotV_val, rotV_val, rotV_val, mem_rotSet, mem_rotSet]
      have hr : ∀ y : Fin (2 * k + 1), rot 1 (rot t y) = rot (t + 1) y := fun y =>
        Fin.ext (by rw [rot_val, rot_val, rot_val, Nat.mod_add_mod, Nat.add_assoc])
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨rot t y, rot_mem_rotSet.mpr hy, hr y⟩
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨y, hy, rfl⟩ := mem_rotSet.mp hz
        exact ⟨y, hy, (hr y).symm⟩
    have hadj : (SG (2 * k + 1) k).Adj (rotV t u) (rotV 1 (rotV t u)) := adj_rot_one hk _
    rw [h]
    refine (SimpleGraph.edist_triangle (v := rotV t u)).trans ?_
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add ih (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl hadj))

theorem free_rot {u : SGVert (2 * k + 1) k} {i : Fin (2 * k + 1)} (hi : Fr u.1 i) (t : ℕ) :
    Fr (rotV t u).1 (rot t i) := by
  unfold Fr
  rw [← rot_cycSucc, rotV_val, rot_mem_rotSet, rot_mem_rotSet]
  exact hi

/-- **`SG(2k+1,k)` is the cycle `C_{2k+1}`**: the free edge gives a bijection from its vertices to the positions
`0, …, 2k` under which adjacent vertices are exactly those at consecutive positions. -/
theorem r1_cycle (hk : 1 ≤ k) : ∃ e : SGVert (2 * k + 1) k ≃ Fin (2 * k + 1),
    ∀ u v, (SG (2 * k + 1) k).Adj u v ↔ (e v = cycSucc (e u) ∨ e u = cycSucc (e v)) := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : SGVert (2 * k + 1) k → Fin (2 * k + 1), ∀ u, Fr u.1 (f u) :=
    ⟨fun u => (exists_free u).choose, fun u => (exists_free u).choose_spec⟩
  have hinj : Function.Injective f := fun u v h => eq_of_free (hf u) (h ▸ hf v)
  have hsurj : Function.Surjective f := by
    intro j
    obtain ⟨u, -⟩ := exists_fam (n := 2 * k + 1) (k := k) le_rfl k
    obtain ⟨t, ht⟩ : ∃ t, rot t (f u) = j := by
      have h1 := (f u).isLt
      refine ⟨j.val + (2 * k + 1) - (f u).val, Fin.ext ?_⟩
      rw [rot_val, show (f u).val + (j.val + (2 * k + 1) - (f u).val) = j.val + (2 * k + 1) by omega,
        Nat.add_mod_right]
      exact Nat.mod_eq_of_lt j.isLt
    exact ⟨rotV t u, free_unique _ (hf _) (ht ▸ free_rot (hf u) t)⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun u v => ?_⟩
  change (SG (2 * k + 1) k).Adj u v ↔ (f v = cycSucc (f u) ∨ f u = cycSucc (f v))
  -- a vertex whose free edge is the next one is the rotation by one position
  have hnext : ∀ u v : SGVert (2 * k + 1) k, f v = cycSucc (f u) → (SG (2 * k + 1) k).Adj u v := by
    intro u v h
    have h1 : Fr (rotV 1 u).1 (cycSucc (f u)) := free_rot (hf u) 1
    have h2 : v = rotV 1 u := eq_of_free (h ▸ hf v) h1
    rw [h2]
    exact adj_rot_one hk u
  constructor
  · intro h
    rcases free_step hk h (hf u) with h1 | h1
    · exact Or.inl (free_unique v (hf v) h1)
    · right
      rw [free_unique v (hf v) h1, cycSucc_cycPred]
  · rintro (h | h)
    · exact hnext u v h
    · exact (hnext v u h).symm

/-- **`D(SG(2k+1,k)) ≤ k`.** -/
theorem r1_upper (hk : 1 ≤ k) : (SG (2 * k + 1) k).ediam ≤ (k : ℕ∞) := by
  rw [SimpleGraph.ediam_le_iff]
  intro u v
  obtain ⟨i, hi⟩ := exists_free u
  obtain ⟨j, hj⟩ := exists_free v
  have hil := i.isLt
  have hjl := j.isLt
  obtain ⟨t, ht, htj⟩ : ∃ t, t ≤ 2 * k ∧ rot t i = j := by
    by_cases h : i.val ≤ j.val
    · refine ⟨j.val - i.val, by omega, Fin.ext ?_⟩
      rw [rot_val, show i.val + (j.val - i.val) = j.val by omega]
      exact Nat.mod_eq_of_lt hjl
    · refine ⟨j.val + (2 * k + 1) - i.val, by omega, Fin.ext ?_⟩
      rw [rot_val, show i.val + (j.val + (2 * k + 1) - i.val) = j.val + (2 * k + 1) by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt hjl
  have hv : v = rotV t u := by
    refine eq_of_free hj ?_
    rw [← htj]
    exact free_rot hi t
  by_cases h : t ≤ k
  · rw [hv]
    exact (edist_rot_le hk u t).trans (by exact_mod_cast h)
  · have hu : rotV (2 * k + 1 - t) v = u := by
      rw [hv]
      exact rotV_rotV (by omega) u
    rw [SimpleGraph.edist_comm]
    have h1 := edist_rot_le hk v (2 * k + 1 - t)
    rw [hu] at h1
    refine h1.trans ?_
    have h2 : 2 * k + 1 - t ≤ k := by omega
    exact_mod_cast h2

end

end SGDiam.Mono
