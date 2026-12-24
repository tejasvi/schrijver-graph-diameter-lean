import SGDiam.Mono.Prop41
import SGDiam.Mono.Upper

/-!
# The order of the diameter

Two consequences of Theorem 4.3 of the note, `D(SG(2k+r,k)) ≤ ⌈k/⌊r/2⌋⌉ + 1`.

* `order`: with Proposition 4.1, `k/r ≤ D(SG(2k+r,k)) < 5k/r` for `2 ≤ r ≤ k`.
* `not_three`: for `r = 6` and for `r ≥ 8` the diameter is not `3k/(r+2) + O(1)`. Indeed `D < 2k/r + 2` for even `r` and
  `D < 2k/(r-1) + 2` for odd `r`, and `2/r < 3/(r+2)` for `r > 4`, `2/(r-1) < 3/(r+2)` for `r > 7`.
-/

namespace SGDiam.Mono

open SGCrit

/-- `k/r ≤ D(SG(2k+r,k)) < 5k/r` for `2 ≤ r ≤ k`. -/
theorem order : stmt_order := by
  intro k r hr hrk
  have h1 := prop41 k r (by omega) (by omega)
  have h2 := (upper_cor k r (by omega) hr).2.2
  obtain ⟨D, hD⟩ : ∃ D, D = (SG (2 * k + r) k).diam := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (k + r - 2) / r := ⟨_, rfl⟩
  rw [← hD] at h1 h2 ⊢
  have h4 := Nat.div_add_mod (k + r - 2) r
  have h5 := Nat.mod_lt (k + r - 2) (show 0 < r by omega)
  rw [← hq] at h1 h4
  have h6 : r * (q + 1) ≤ r * D := Nat.mul_le_mul_left r h1
  have h7 : r * (q + 1) = r * q + r := by ring
  exact ⟨by omega, by omega⟩

/-- For `r = 6` and for `r ≥ 8`, `D(SG(2k+r,k))` is not `3k/(r+2) + O(1)`. -/
theorem not_three : stmt_not_three := by
  intro r hr C
  obtain ⟨k, hk⟩ : ∃ k, k = (r + 2) * r * (C + 2) := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by
    rw [hk]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  refine ⟨k, hk1, ?_⟩
  have h := upper_cor k r hk1 (by omega)
  obtain ⟨D, hD⟩ : ∃ D, D = (SG (2 * k + r) k).diam := ⟨_, rfl⟩
  rw [← hD] at h ⊢
  by_contra hcon
  have hcon' := not_lt.mp hcon
  rcases Nat.even_or_odd r with he | ho
  · have h1 : r * D + 1 ≤ 2 * k + 2 * r := h.1 he
    have e1 := Nat.mul_le_mul_left r hcon'
    have e2 := Nat.mul_le_mul_left (r + 2) h1
    have e3 : r * ((r + 2) * (D + C)) = (r + 2) * (r * D) + (r + 2) * r * C := by ring
    have e4 : (r + 2) * (r * D + 1) = (r + 2) * (r * D) + (r + 2) := by ring
    have e5 : (r + 2) * (2 * k + 2 * r) + (r + 2) * r * C = (2 * r + 4) * k + (r + 2) * r * (C + 2) := by ring
    have e6 : (2 * r + 5) * k ≤ 3 * r * k := Nat.mul_le_mul_right k (by omega)
    have e7 : (2 * r + 5) * k = (2 * r + 4) * k + k := by ring
    have e8 : r * (3 * k) = 3 * r * k := by ring
    omega
  · obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
    have hq : 8 ≤ q := by
      obtain ⟨j, hj⟩ := ho
      omega
    have h1 := h.2.1 ho
    rw [Nat.add_sub_cancel] at h1
    have h1' : q * D + 1 ≤ 2 * k + 2 * q := h1
    have e1 := Nat.mul_le_mul_left q hcon'
    have e2 := Nat.mul_le_mul_left (q + 3) h1'
    have e3 : q * ((q + 1 + 2) * (D + C)) = (q + 3) * (q * D) + (q + 3) * q * C := by ring
    have e4 : (q + 3) * (q * D + 1) = (q + 3) * (q * D) + (q + 3) := by ring
    have e5 : (q + 3) * (2 * k + 2 * q) + (q + 3) * q * C = (2 * q + 6) * k + (q + 3) * q * (C + 2) := by ring
    have e6 : (2 * q + 7) * k ≤ 3 * q * k := Nat.mul_le_mul_right k (by omega)
    have e7 : (2 * q + 7) * k = (2 * q + 6) * k + k := by ring
    have e8 : q * (3 * k) = 3 * q * k := by ring
    have e9 : (q + 1 + 2) * (q + 1) * (C + 2) = (q + 3) * q * (C + 2) + (q + 3) * (C + 2) := by ring
    omega

end SGDiam.Mono
