import SGDiam.Mono.Lift
import SGDiam.Mono.Lower

/-!
# `SG(n,k)` is connected for `n ≥ 2k ≥ 2`

Mathlib's `SimpleGraph.diam` is `0` for a disconnected graph, so statements about `diam` need connectivity. For
`n = 2k` the graph has two adjacent vertices (`ediam_two_mul`). For the step from `n` to `n + 1`: all vertices that
are mergeable at the same position are joined (`edist_le_of_merge`), every vertex is mergeable at some position
(`exists_merge`), and for any two consecutive positions some vertex is mergeable at both (`exists_avoid`).
-/

namespace SGDiam.Mono

open SGCrit

theorem cycSucc_iter {N : ℕ} (y : Fin N) (t : ℕ) : (cycSucc^[t] y).val = (y.val + t) % N := by
  induction t with
  | zero => exact (Nat.mod_eq_of_lt y.isLt).symm
  | succ t ih => rw [Function.iterate_succ_apply', cycSucc_val, ih, Nat.mod_add_mod, Nat.add_assoc]

/-- Every position is reached from every other one by successors. -/
theorem exists_iter {N : ℕ} (y y' : Fin N) : ∃ t, cycSucc^[t] y = y' := by
  have h1 := y.isLt
  refine ⟨y'.val + N - y.val, Fin.ext ?_⟩
  rw [cycSucc_iter, show y.val + (y'.val + N - y.val) = y'.val + N by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt y'.isLt

/-- Every vertex of `SG(N,k)`, `N > 2k`, is mergeable at some position. -/
theorem exists_merge {N k : ℕ} (hN : 2 * k < N) (w : SGVert N k) : ∃ y, Merge w.1 y := by
  by_contra h
  have hab : AllBad w.1 w.1 := allBad_of_no_merge fun y hy => h ⟨y, hy.1⟩
  have h1 := inc_add w.2.2 w.2.2 rfl hab.noEE
  have h2 : cnt (fun i => Only w.1 w.1 i ∧ Out w.1 w.1 (cycSucc i)) = cnt (fun i => i ∈ (∅ : Finset (Fin N))) :=
    cnt_congr fun i => ⟨fun e => absurd e.1.1 e.1.2, fun e => absurd e (Finset.notMem_empty i)⟩
  have h3 : cnt (fun i => Out w.1 w.1 i ∧ Only w.1 w.1 (cycSucc i)) = cnt (fun i => i ∈ (∅ : Finset (Fin N))) :=
    cnt_congr fun i => ⟨fun e => absurd e.2.1 e.2.2, fun e => absurd e (Finset.notMem_empty i)⟩
  rw [cnt_mem, Finset.card_empty] at h2 h3
  have h4 := w.2.1
  omega

/-- For any position `z` some vertex avoids `z` and `z + 1`. -/
theorem exists_avoid {N k : ℕ} (hN : 2 * k + 1 ≤ N) (hk : 1 ≤ k) (z : Fin N) :
    ∃ w : SGVert N k, z ∉ w.1 ∧ cycSucc z ∉ w.1 := by
  obtain ⟨u, hu⟩ := exists_fam hN k
  have hzl := z.isLt
  obtain ⟨x, hx⟩ : ∃ x : Fin N, x.val = 2 * k - 1 := ⟨⟨2 * k - 1, by omega⟩, rfl⟩
  have hx1 : x ∉ u.1 := by
    rw [hu]
    rintro ⟨j, hj, h | h⟩ <;> omega
  have hx2 : cycSucc x ∉ u.1 := by
    rw [hu, cycSucc_val_of_lt (by omega)]
    rintro ⟨j, hj, h | h⟩ <;> omega
  obtain ⟨a, ha⟩ : ∃ a : ℕ, rot a x = z := by
    refine ⟨z.val + N - (2 * k - 1), Fin.ext ?_⟩
    rw [rot_val, hx, show 2 * k - 1 + (z.val + N - (2 * k - 1)) = z.val + N by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt hzl
  refine ⟨rotV a u, ?_, ?_⟩
  · rw [← ha, rotV_val, rot_mem_rotSet]
    exact hx1
  · rw [← ha, ← rot_cycSucc, rotV_val, rot_mem_rotSet]
    exact hx2

/-- `SG(2k,k)`, `k ≥ 1`: two different vertices are adjacent. -/
theorem ediam_two_mul {k : ℕ} (hk : 1 ≤ k) : (SG (2 * k) k).ediam ≤ 1 := by
  rw [SimpleGraph.ediam_le_iff]
  intro u v
  rw [SimpleGraph.edist_le_one_iff_adj_or_eq]
  by_contra hno
  rw [not_or] at hno
  -- a vertex contains exactly one of any two consecutive positions
  have halt : ∀ (w : SGVert (2 * k) k) (i : Fin (2 * k)), cycSucc i ∈ w.1 ↔ i ∉ w.1 := by
    intro w i
    constructor
    · exact fun h h' => w.2.2 i h' h
    · intro h
      by_contra h'
      have h1 := cnt_or (P := fun _ : Fin (2 * k) => True) (Q := fun i => i ∈ w.1 ∨ cycSucc i ∈ w.1)
        (R := fun i => i ∉ w.1 ∧ cycSucc i ∉ w.1) (fun i => by tauto) (fun i e1 e2 => by tauto)
      have h2 : cnt (fun i => i ∈ w.1 ∨ cycSucc i ∈ w.1) = cnt (fun i => i ∈ w.1) + cnt (fun i => cycSucc i ∈ w.1) :=
        cnt_or (fun _ => Iff.rfl) (fun i e1 e2 => w.2.2 i e1 e2)
      have h3 := cnt_shift (fun i => i ∈ w.1)
      have h4 : cnt (fun j => j ∈ ({i} : Finset (Fin (2 * k)))) ≤ cnt (fun i => i ∉ w.1 ∧ cycSucc i ∉ w.1) :=
        cnt_mono fun j hj => by
          rw [Finset.mem_singleton] at hj
          subst hj
          exact ⟨h, h'⟩
      rw [cnt_mem, Finset.card_singleton] at h4
      rw [cnt_true] at h1
      rw [cnt_mem] at h2 h3
      have h5 := w.2.1
      omega
  apply hno.1
  apply adj_of_disj hk
  intro x hx hx'
  apply hno.2
  have key : ∀ t : ℕ, cycSucc^[t] x ∈ u.1 ↔ cycSucc^[t] x ∈ v.1 := by
    intro t
    induction t with
    | zero => exact ⟨fun _ => hx', fun _ => hx⟩
    | succ t ih => rw [Function.iterate_succ_apply', halt u, halt v, ih]
  apply Subtype.ext
  ext i
  obtain ⟨t, ht⟩ := exists_iter x i
  rw [← ht]
  exact key t

/-- If `SG(n,k)` has finite extended diameter, then so has `SG(n+1,k)` (`n ≥ 2k ≥ 2`). -/
theorem ediam_succ_ne_top {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) (h : (SG n k).ediam ≠ ⊤) :
    (SG (n + 1) k).ediam ≠ ⊤ := by
  have hmax : max 2 (SG n k).ediam ≠ ⊤ := by
    rcases le_total 2 (SG n k).ediam with h' | h'
    · rw [max_eq_right h']
      exact h
    · rw [max_eq_left h']
      exact ENat.natCast_ne_top 2
  have hreach : ∀ {u v : SGVert (n + 1) k} {y}, Merge u.1 y → Merge v.1 y → (SG (n + 1) k).Reachable u v :=
    fun hu hv => SimpleGraph.reachable_of_edist_ne_top
      (ne_top_of_le_ne_top hmax (edist_le_of_merge hk (by omega) hu hv))
  have hchain : ∀ (t : ℕ) (y : Fin (n + 1)) (u v : SGVert (n + 1) k), Merge u.1 y → Merge v.1 (cycSucc^[t] y) →
      (SG (n + 1) k).Reachable u v := by
    intro t
    induction t with
    | zero => exact fun y u v hu hv => hreach hu hv
    | succ t ih =>
      intro y u v hu hv
      obtain ⟨w, hw1, hw2⟩ := exists_avoid (N := n + 1) (k := k) (by omega) hk (cycSucc y)
      have m1 : Merge w.1 y := ⟨fun e => hw2 e.2, fun e => hw1 e.1⟩
      have m2 : Merge w.1 (cycSucc y) := ⟨fun e => hw1 e.1, fun e => hw2 e.1⟩
      rw [Function.iterate_succ_apply] at hv
      exact (hreach hu m1).trans (ih (cycSucc y) w v m2 hv)
  have hpre : (SG (n + 1) k).Preconnected := by
    intro u v
    obtain ⟨y, hy⟩ := exists_merge (by omega) u
    obtain ⟨y', hy'⟩ := exists_merge (by omega) v
    obtain ⟨t, ht⟩ := exists_iter y y'
    exact hchain t y u v hy (ht ▸ hy')
  obtain ⟨u, -⟩ := exists_fam (n := n + 1) (k := k) (by omega) k
  have hne : Nonempty (SGVert (n + 1) k) := ⟨u⟩
  exact SimpleGraph.connected_iff_ediam_ne_top.mp ⟨hpre⟩

/-- `SG(2k+r,k)`, `k ≥ 1`, has finite extended diameter. -/
theorem ediam_ne_top {k : ℕ} (hk : 1 ≤ k) (r : ℕ) : (SG (2 * k + r) k).ediam ≠ ⊤ := by
  induction r with
  | zero => exact ne_top_of_le_ne_top (ENat.natCast_ne_top 1) (ediam_two_mul hk)
  | succ r ih => exact ediam_succ_ne_top (n := 2 * k + r) hk (by omega) ih

end SGDiam.Mono
