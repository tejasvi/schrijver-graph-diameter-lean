import SGDiam.BFS

/-!
# Rotations of `SG(n,k)`

Rotation by `a` steps of the ground set (`SGCrit.rot`, `SGCrit.rotSet`) maps vertices of `SG(n,k)` to vertices and
preserves adjacency (`rotHom`); rotating by `n - a` more steps gives back the vertex (`rotV_rotV`). Hence rotations
preserve distances (`edist_rotV`). On bitmasks, rotation by `a` steps is `rotMask n a` (`maskOf_rotV`).
-/

namespace SGDiam

open SGCrit

theorem rot_val {n : ℕ} (a : ℕ) (i : Fin n) : (rot a i).val = (i.val + a) % n := rfl

theorem rot_rot_of_add {n a b : ℕ} (h : a + b = n) (i : Fin n) : rot b (rot a i) = i := by
  apply Fin.ext
  rw [rot_val, rot_val, Nat.mod_add_mod, Nat.add_assoc, h, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Rotation of a vertex of `SG(n,k)` by `a` steps. -/
def rotV {n k : ℕ} (a : ℕ) (U : SGVert n k) : SGVert n k :=
  ⟨rotSet a U.1, (card_rotSet a U.1).trans U.2.1, U.2.2.rotSet a⟩

theorem rotV_val {n k : ℕ} (a : ℕ) (U : SGVert n k) : (rotV a U).1 = rotSet a U.1 := rfl

theorem rotV_adj {n k : ℕ} (a : ℕ) {U W : SGVert n k} (h : (SG n k).Adj U W) :
    (SG n k).Adj (rotV a U) (rotV a W) := by
  obtain ⟨hne, hd⟩ := h
  refine ⟨fun e => hne (Subtype.ext (rotSet_injective a ?_)), ?_⟩
  · exact congrArg Subtype.val e
  · rw [rotV_val, rotV_val, disjoint_rotSet]
    exact hd

/-- Rotation by `a` steps as a graph homomorphism of `SG(n,k)`. -/
def rotHom {n k : ℕ} (a : ℕ) : SG n k →g SG n k := ⟨rotV a, fun h => rotV_adj a h⟩

/-- Graph homomorphisms do not increase distances. -/
theorem edist_hom_le {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) (u v : V) :
    H.edist (f u) (f v) ≤ G.edist u v := by
  by_cases hr : G.Reachable u v
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
    rw [← hp]
    calc H.edist (f u) (f v) ≤ ((p.map f).length : ℕ∞) := SimpleGraph.edist_le _
      _ = p.length := by rw [SimpleGraph.Walk.length_map]
  · rw [SimpleGraph.edist_eq_top_of_not_reachable hr]
    exact le_top

theorem rotV_rotV {n k a b : ℕ} (h : a + b = n) (U : SGVert n k) : rotV b (rotV a U) = U := by
  apply Subtype.ext
  rw [rotV_val, rotV_val]
  ext x
  rw [mem_rotSet]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := mem_rotSet.mp hy
    rw [rot_rot_of_add h]
    exact hz
  · intro hx
    exact ⟨rot a x, rot_mem_rotSet.mpr hx, rot_rot_of_add h x⟩

/-- Rotations preserve distances. -/
theorem edist_rotV {n k a : ℕ} (ha : a ≤ n) (U W : SGVert n k) :
    (SG n k).edist (rotV a U) (rotV a W) = (SG n k).edist U W := by
  apply le_antisymm (edist_hom_le (rotHom a) U W)
  have h := edist_hom_le (rotHom (n - a)) (rotV a U) (rotV a W)
  have e1 : (rotHom (n - a) : SG n k →g SG n k) (rotV a U) = U := rotV_rotV (by omega) U
  have e2 : (rotHom (n - a) : SG n k →g SG n k) (rotV a W) = W := rotV_rotV (by omega) W
  rw [e1, e2] at h
  exact h

/-- Rotation by `a` steps (`a ≤ n`) of an `n`-bit mask. -/
def rotMask (n a m : ℕ) : ℕ := ((m <<< a) ||| (m >>> (n - a))) &&& (2 ^ n - 1)

theorem maskOf_rotV {n k a : ℕ} (ha : a ≤ n) (U : SGVert n k) :
    maskOf (rotV a U).1 = rotMask n a (maskOf U.1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Bool.eq_iff_iff, testBit_maskOf, rotMask, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, decide_eq_true_eq, testBit_maskOf, testBit_maskOf, rotV_val]
  constructor
  · rintro ⟨x, hx, hxj⟩
    obtain ⟨i, hi, rfl⟩ := mem_rotSet.mp hx
    have hin := i.isLt
    rw [rot_val] at hxj
    have hjn : j < n := by
      rw [← hxj]
      exact Nat.mod_lt _ (by omega)
    refine ⟨?_, hjn⟩
    by_cases hlt : i.val + a < n
    · rw [Nat.mod_eq_of_lt hlt] at hxj
      exact Or.inl ⟨by omega, i, hi, by omega⟩
    · rw [Nat.mod_eq_sub_mod (show i.val + a ≥ n by omega),
        Nat.mod_eq_of_lt (show i.val + a - n < n by omega)] at hxj
      exact Or.inr ⟨i, hi, by omega⟩
  · rintro ⟨⟨hja, i, hi, hij⟩ | ⟨i, hi, hij⟩, hjn⟩
    · refine ⟨rot a i, rot_mem_rotSet.mpr hi, ?_⟩
      show (i.val + a) % n = j
      rw [Nat.mod_eq_of_lt (show i.val + a < n by omega)]
      omega
    · have hin := i.isLt
      refine ⟨rot a i, rot_mem_rotSet.mpr hi, ?_⟩
      show (i.val + a) % n = j
      rw [Nat.mod_eq_sub_mod (show i.val + a ≥ n by omega),
        Nat.mod_eq_of_lt (show i.val + a - n < n by omega)]
      omega

end SGDiam
