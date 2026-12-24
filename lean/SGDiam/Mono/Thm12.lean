import SGDiam.Mono.Conn
import SGDiam.SpecMono

/-!
# Theorem 1.2 of the note: `D(SG(2k+r+1,k)) ≤ D(SG(2k+r,k))` for `r ≥ 2`, `k ≤ 3r + 4`

For `k = 1` both graphs are complete. Let `k ≥ 2`. Two vertices of `SG(2k+r+1,k)` that are mergeable at a common
position are at distance at most `max {2, D(SG(2k+r,k))}` (`edist_le_of_merge`), which is `D(SG(2k+r,k))` by
`two_le_ediam`. All other pairs are adjacent if they have no common element, and otherwise `near2`, `near3` or `near4`
gives a distance of at most `2`, `3` or `4`; the lower bounds `two_le_ediam`, `three_le_ediam` and `four_le_ediam`
show that this is at most `D(SG(2k+r,k))`.
-/

namespace SGDiam.Mono

open SGCrit

theorem ediam_one_le {n : ℕ} : (SG n 1).ediam ≤ 1 := by
  rw [SimpleGraph.ediam_le_iff]
  intro u v
  rw [SimpleGraph.edist_le_one_iff_adj_or_eq]
  by_cases h : u = v
  · exact Or.inr h
  · left
    refine ⟨h, ?_⟩
    rw [Finset.disjoint_left]
    intro i hi hi'
    apply h
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp u.2.1
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp v.2.1
    rw [ha, Finset.mem_singleton] at hi
    rw [hb, Finset.mem_singleton] at hi'
    exact Subtype.ext (by rw [ha, hb, ← hi, ← hi'])

theorem one_le_ediam {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k + 1 ≤ n) : 1 ≤ (SG n k).ediam := by
  obtain ⟨u, v, hs⟩ := exists_pair (n := n) (k := k) (s := 0) hn (by omega)
  have hne : u ≠ v := by
    intro e
    subst e
    have := cnt_both_self u
    omega
  have : Nontrivial (SGVert n k) := ⟨u, v, hne⟩
  exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr SimpleGraph.ediam_ne_zero)

/-- Theorem 1.2 of the note with the extended diameter. -/
theorem thm12_ediam {k r : ℕ} (hk : 1 ≤ k) (hr : 2 ≤ r) (hkr : k ≤ 3 * r + 4) :
    (SG (2 * k + r + 1) k).ediam ≤ (SG (2 * k + r) k).ediam := by
  by_cases hk1 : k = 1
  · subst hk1
    exact ediam_one_le.trans (one_le_ediam le_rfl (by omega))
  have h2 : 2 ≤ (SG (2 * k + r) k).ediam := two_le_ediam (by omega) (by omega)
  rw [SimpleGraph.ediam_le_iff]
  intro u v
  by_cases hm : ∃ y, Merge u.1 y ∧ Merge v.1 y
  · obtain ⟨y, hu, hv⟩ := hm
    refine (edist_le_of_merge hk (by omega) hu hv).trans ?_
    exact max_le h2 le_rfl
  · have hab : AllBad u.1 v.1 := allBad_of_no_merge fun y h => hm ⟨y, h⟩
    have o := cnt_out u.1 v.1
    have a := cnt_only_add u.1 v.1
    have cu := u.2.1
    have cv := v.2.1
    by_cases c0 : cnt (Both u.1 v.1) = 0
    · have hadj : (SG (2 * k + r + 1) k).Adj u v := by
        apply adj_of_disj hk
        intro i h1 h2'
        have h3 : cnt (fun j => j ∈ ({i} : Finset (Fin (2 * k + r + 1)))) ≤ cnt (Both u.1 v.1) := by
          refine cnt_mono fun j hj => ?_
          rw [Finset.mem_singleton] at hj
          subst hj
          exact ⟨h1, h2'⟩
        rw [cnt_mem, Finset.card_singleton] at h3
        omega
      exact (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl hadj)).trans (le_trans one_le_two h2)
    · by_cases c1 : k ≤ cnt (Out u.1 v.1)
      · exact (near2 hk hab c1).trans h2
      · by_cases c2 : 2 * cnt (Both u.1 v.1) ≤ cnt (Out u.1 v.1)
        · exact (near3 hk hab c2).trans (three_le_ediam (by omega) (by omega))
        · exact (near4 hk hab (by omega)).trans (four_le_ediam (by omega) (by omega))

/-- **Theorem 1.2 of the note**: `D(SG(2k+r+1,k)) ≤ D(SG(2k+r,k))` for `r ≥ 2` and `k ≤ 3r + 4`. -/
theorem thm12 : stmt_thm12 := by
  intro k r hk hr hkr
  exact ENat.toNat_le_toNat (thm12_ediam hk hr hkr) (ediam_ne_top hk r)

/-- `SG(n,k)` is connected for `n ≥ 2k ≥ 2`. -/
theorem connected : stmt_connected := by
  intro n k hk hn
  obtain ⟨r, rfl⟩ : ∃ r, n = 2 * k + r := ⟨n - 2 * k, by omega⟩
  have hne : (SG (2 * k + r) k).ediam ≠ ⊤ := ediam_ne_top hk r
  have hv : Nonempty (SGVert (2 * k + r) k) := by
    classical
    refine ⟨⟨Finset.univ.image (fun j : Fin k => (⟨2 * j.val, by have := j.isLt; omega⟩ : Fin (2 * k + r))), ?_, ?_⟩⟩
    · rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
      intro a b hab
      have h3 : 2 * a.val = 2 * b.val := congrArg Fin.val hab
      exact Fin.ext (by omega)
    · intro i hi hi'
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hi'
      have hal := a.isLt
      have h3 : 2 * b.val = (cycSucc (⟨2 * a.val, by omega⟩ : Fin (2 * k + r))).val := congrArg Fin.val hb
      rw [cycSucc_val_of_lt (show 2 * a.val + 1 < 2 * k + r by omega)] at h3
      have h4 : 2 * b.val = 2 * a.val + 1 := h3
      omega
  exact SimpleGraph.connected_of_ediam_ne_top hne

end SGDiam.Mono
