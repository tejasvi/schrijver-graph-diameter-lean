import SGDiam.Rot

/-!
# The check for `diam (SG n k) = D + 1`

`diamCheck n k D reps s l` checks by evaluation, for the list `L = sgMasks n k` of vertex bitmasks:
* `L` is strictly increasing, so it has no duplicates;
* every entry of `reps` is an index of `L`, and every bitmask of `L` has a rotation (by `a < n` steps) that is
  the bitmask at one of these indices;
* from each index in `reps`, breadth-first search reaches every index within `D + 1` steps;
* from index `s`, index `l` is reached at step `D + 1` and not before.
`diam_eq_of_check` turns this into `(SG n k).diam = D + 1` (for `k ≥ 1`): rotations preserve distances, so
every vertex has eccentricity at most `D + 1`. `dist_eq_of_check` reads off the distance of two given vertices.
-/

namespace SGDiam

open SGCrit

/-- Every bitmask in `L` has a rotation in `R`. -/
def coverAll (n : ℕ) (R L : List ℕ) : Bool :=
  L.all (fun m => (List.range n).any (fun a => memNat (rotMask n a m) R))

theorem coverAll_spec {n : ℕ} {R L : List ℕ} (h : coverAll n R L = true) {m : ℕ} (hm : m ∈ L) :
    ∃ a < n, rotMask n a m ∈ R := by
  unfold coverAll at h
  rw [List.all_eq_true] at h
  obtain ⟨a, ha, hc⟩ := List.any_eq_true.mp (h m hm)
  exact ⟨a, List.mem_range.mp ha, (memNat_iff _ _).mp hc⟩

/-- The check for `diam (SG n k) = D + 1`, with rotation-orbit representatives `reps` (indices into
`sgMasks n k`) and a pair of indices `(s, l)` at distance `D + 1`. -/
def diamCheck (n k D : ℕ) (reps : List ℕ) (s l : ℕ) : Bool :=
  let L := sgMasks n k
  let A := adjLists L
  incr L && reps.all (fun r => Nat.blt r L.length) &&
    coverAll n (reps.map (fun r => L[r]?.getD 0)) L &&
    reps.all (fun r => Nat.beq (reach A r (D + 1)) (2 ^ L.length - 1)) &&
    Nat.blt s L.length && Nat.blt l L.length && pairCheck A s D l

theorem diam_eq_of_check {n k D : ℕ} {reps : List ℕ} {s l : ℕ} (hk : 1 ≤ k)
    (h : diamCheck n k D reps s l = true) : (SG n k).diam = D + 1 := by
  simp only [diamCheck, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hinc, hrng⟩, hcov⟩, hfull⟩, hs⟩, hl⟩, hpair⟩ := h
  have hnd := nodup_of_incr hinc
  have hle : (SG n k).ediam ≤ (D + 1 : ℕ) := by
    rw [SimpleGraph.ediam_le_iff]
    intro U W
    obtain ⟨a, ha, hR⟩ := coverAll_spec hcov (mem_sgMasks U)
    rw [List.mem_map] at hR
    obtain ⟨r, hr, hrm⟩ := hR
    have hrlt : r < (sgMasks n k).length := by
      have h' := List.all_eq_true.mp hrng r hr
      rw [Nat.blt_eq] at h'
      exact h'
    have hrget : (sgMasks n k)[r]? = some (rotMask n a (maskOf U.1)) := by
      rw [List.getElem?_eq_getElem hrlt] at hrm ⊢
      rw [Option.getD_some] at hrm
      rw [hrm]
    have hU : rotV a U = vtx (List.mem_of_getElem? hrget) :=
      (vtx_maskOf (rotV a U)).symm.trans (vtx_congr _ _ (maskOf_rotV ha.le U))
    rw [← edist_rotV ha.le U W, hU]
    obtain ⟨j, mj, hj, hjW⟩ := exists_index (rotV a W)
    rw [← hjW, edist_le_iff hk hnd hrget hj]
    have hf := List.all_eq_true.mp hfull r hr
    rw [Nat.beq_eq] at hf
    rw [hf, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    exact (List.getElem?_eq_some_iff.mp hj).1
  have hslt : s < (sgMasks n k).length := by
    rw [Nat.blt_eq] at hs
    exact hs
  have hllt : l < (sgMasks n k).length := by
    rw [Nat.blt_eq] at hl
    exact hl
  have he := edist_eq_of_pairCheck hk hnd (List.getElem?_eq_getElem hslt) (List.getElem?_eq_getElem hllt) hpair
  have hge : ((D + 1 : ℕ) : ℕ∞) ≤ (SG n k).ediam := by
    rw [← he]
    exact SimpleGraph.edist_le_ediam
  have heq : (SG n k).ediam = (D + 1 : ℕ) := le_antisymm hle hge
  rw [SimpleGraph.diam, heq]
  rfl

/-- The distance of two given vertices, read off the breadth-first search from the index of the first. -/
theorem dist_eq_of_check {n k t s l : ℕ} (hk : 1 ≤ k) (U W : SGVert n k) (hinc : incr (sgMasks n k) = true)
    (hs : (sgMasks n k)[s]? = some (maskOf U.1)) (hl : (sgMasks n k)[l]? = some (maskOf W.1))
    (h : pairCheck (adjLists (sgMasks n k)) s t l = true) : (SG n k).dist U W = t + 1 := by
  have e := edist_eq_of_pairCheck hk (nodup_of_incr hinc) hs hl h
  rw [(vtx_congr _ (mem_sgMasks U) rfl).trans (vtx_maskOf U),
    (vtx_congr _ (mem_sgMasks W) rfl).trans (vtx_maskOf W)] at e
  have hr : (SG n k).Reachable U W :=
    SimpleGraph.reachable_of_edist_ne_top (by rw [e]; exact ENat.natCast_ne_top _)
  have := hr.coe_dist_eq_edist
  rw [e] at this
  exact_mod_cast this

end SGDiam
