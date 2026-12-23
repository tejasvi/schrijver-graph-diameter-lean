import SGDiam.Thm11
import SGDiam.IsoSpec
import SGCrit.Basic

/-!
# Theorem 2.1 of the note: `SG(2k+2,k)` is isomorphic to the reduced drum `D'_{k+1}`

The isomorphism is explicit. Let `n = 2k + 2`. For the drum vertex `u = (i, j)` (layer `0 ≤ i ≤ k`, column `j < n`),
`stab k u` is the set of `x ∈ Fin n` whose offset `e = (x - j + i) mod n` is even with `2 ≤ e ≤ 2i` or odd with
`e ≥ 2i + 3` (`pat`). It is an independent `k`-set of `C_n` (`card_stab`, `indep_stab`), and `stab k (γ u) = stab k u`
(`stab_gam`), so it defines `Phi k` on the classes of `D'_{k+1}`.
* `dbl_stab`: the points `x` with `x` and `x + 1` outside `stab k u` are those with offsets `0` and `2i + 1`; hence
  `Phi k` is injective (`stab_inj`).
* `disj_of_adj`: adjacent drum vertices have disjoint sets.
* `nbr_class`: if the layer of `u` is less than `k`, every independent `k`-set disjoint from `stab k u` is `stab k w`
  for a neighbour `w` of `u`. Such a set is the complement of `stab k u` minus two points, and it contains at most one
  point of each pair of consecutive points of that complement. For `u` in layer `k`, `Phi_adj` applies this to
  `γ(u)`, which lies in layer `0` and has the same set.
* `stab_surj`: every independent `k`-set `S` is some `stab k u`. There are exactly two points `x` with `x` and `x + 1`
  outside `S` (`card_dbl`), at odd distance (`dbl_parity`), and an independent set is determined by these two points
  (`eq_of_dbl`).
* `drumIso`, `st`: the isomorphism (Theorem 2.1 of the note); `thm11_all`: Theorem 1.1 for every `k ≥ 1`, with no
  named input.
-/

namespace SGDiam

open SGCrit

/-! ### Arithmetic modulo `n` -/

theorem mod3 {v n : ℕ} (hv : v < 3 * n) :
    v % n < n ∧ (v = v % n ∨ v = v % n + n ∨ v = v % n + 2 * n) := by
  have hn : 0 < n := by omega
  refine ⟨Nat.mod_lt _ hn, ?_⟩
  rcases Nat.lt_or_ge v n with h1 | h1
  · left
    rw [Nat.mod_eq_of_lt h1]
  · rcases Nat.lt_or_ge v (2 * n) with h2 | h2
    · right; left
      rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
      omega
    · right; right
      rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega

theorem mod4 {v n : ℕ} (hv : v < 4 * n) :
    v % n < n ∧ (v = v % n ∨ v = v % n + n ∨ v = v % n + 2 * n ∨ v = v % n + 3 * n) := by
  have hn : 0 < n := by omega
  refine ⟨Nat.mod_lt _ hn, ?_⟩
  rcases Nat.lt_or_ge v (3 * n) with h | h
  · have := (mod3 h).2
    omega
  · right; right; right
    rw [Nat.mod_eq_sub_mod (by omega : v ≥ n), Nat.mod_eq_sub_mod (by omega : v - n ≥ n),
      Nat.mod_eq_sub_mod (by omega : v - n - n ≥ n), Nat.mod_eq_of_lt (by omega)]
    omega

/-- The pattern of layer `i`, as offsets: even `e` with `2 ≤ e ≤ 2i`, or odd `e ≥ 2i + 3`. -/
def pat (i e : ℕ) : Prop :=
  (e % 2 = 0 ∧ 2 ≤ e ∧ e ≤ 2 * i) ∨ (e % 2 = 1 ∧ 2 * i + 3 ≤ e)

instance (i e : ℕ) : Decidable (pat i e) := by
  unfold pat
  infer_instance

/-- The offset `(x - j + i) mod n`. -/
def offs (n i j x : ℕ) : ℕ :=
  (x + n + i - j) % n

/-- The independent set of the drum vertex `u = (i, j)`: the `x` whose offset lies in the pattern of layer `i`. -/
def stab (k : ℕ) (u : Fin (k + 1) × Fin (2 * (k + 1))) : Finset (Fin (2 * k + 2)) :=
  Finset.univ.filter fun x => pat u.1.val (offs (2 * k + 2) u.1.val u.2.val x.val)

theorem mem_stab {k : ℕ} {u : Fin (k + 1) × Fin (2 * (k + 1))} {x : Fin (2 * k + 2)} :
    x ∈ stab k u ↔
      ((offs (2 * k + 2) u.1.val u.2.val x.val) % 2 = 0 ∧ 2 ≤ offs (2 * k + 2) u.1.val u.2.val x.val ∧
          offs (2 * k + 2) u.1.val u.2.val x.val ≤ 2 * u.1.val) ∨
        ((offs (2 * k + 2) u.1.val u.2.val x.val) % 2 = 1 ∧
          2 * u.1.val + 3 ≤ offs (2 * k + 2) u.1.val u.2.val x.val) := by
  unfold stab
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem ofsN {k : ℕ} (u : Fin (k + 1) × Fin (2 * (k + 1))) {x : ℕ} (hx : x < 2 * k + 2) :
    u.1.val ≤ k ∧ u.2.val < 2 * k + 2 ∧ offs (2 * k + 2) u.1.val u.2.val x < 2 * k + 2 ∧
      (x + (2 * k + 2) + u.1.val - u.2.val = offs (2 * k + 2) u.1.val u.2.val x ∨
        x + (2 * k + 2) + u.1.val - u.2.val = offs (2 * k + 2) u.1.val u.2.val x + (2 * k + 2) ∨
        x + (2 * k + 2) + u.1.val - u.2.val = offs (2 * k + 2) u.1.val u.2.val x + 2 * (2 * k + 2)) := by
  have h1 := u.1.isLt
  have h2 := u.2.isLt
  have m := mod3 (v := x + (2 * k + 2) + u.1.val - u.2.val) (n := 2 * k + 2) (by omega)
  exact ⟨by omega, by omega, m.1, m.2⟩

/-! ### `stab k u` is a vertex of `SG(2k+2,k)` -/

theorem card_pat {k i : ℕ} (hi : i ≤ k) :
    ((Finset.range (2 * k + 2)).filter fun e => pat i e).card = k := by
  have h : ((Finset.range (2 * k + 2)).filter fun e => pat i e) =
      ((Finset.range i).image fun t => 2 * t + 2) ∪
        ((Finset.range (k - i)).image fun t => 2 * i + 3 + 2 * t) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
    unfold pat
    constructor
    · rintro ⟨he, ⟨h1, h2, h3⟩ | ⟨h1, h2⟩⟩
      · exact Or.inl ⟨(e - 2) / 2, by omega, by omega⟩
      · exact Or.inr ⟨(e - 2 * i - 3) / 2, by omega, by omega⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> omega
  have hd : Disjoint ((Finset.range i).image fun t => 2 * t + 2)
      ((Finset.range (k - i)).image fun t => 2 * i + 3 + 2 * t) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [Finset.mem_image, Finset.mem_range] at h1 h2
    obtain ⟨t, ht, rfl⟩ := h1
    obtain ⟨s, hs, hs'⟩ := h2
    omega
  have i1 : Function.Injective fun t : ℕ => 2 * t + 2 := fun a b hab => by
    have : 2 * a + 2 = 2 * b + 2 := hab
    omega
  have i2 : Function.Injective fun t : ℕ => 2 * i + 3 + 2 * t := fun a b hab => by
    have : 2 * i + 3 + 2 * a = 2 * i + 3 + 2 * b := hab
    omega
  rw [h, Finset.card_union_eq_card_add_card.mpr hd, Finset.card_image_of_injective _ i1,
    Finset.card_image_of_injective _ i2, Finset.card_range, Finset.card_range]
  omega

theorem card_stab (k : ℕ) (u : Fin (k + 1) × Fin (2 * (k + 1))) : (stab k u).card = k := by
  have hu1 := u.1.isLt
  have hu2 := u.2.isLt
  refine Eq.trans ?_ (card_pat (k := k) (i := u.1.val) (by omega))
  apply Finset.card_nbij' (fun x : Fin (2 * k + 2) => offs (2 * k + 2) u.1.val u.2.val x.val)
    (fun e => (⟨(e + u.2.val + (2 * k + 2) - u.1.val) % (2 * k + 2), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k + 2)))
  · intro x hx
    rw [Finset.mem_coe] at hx ⊢
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨(ofsN u x.isLt).2.2.1, mem_stab.mp hx⟩
  · intro e he
    rw [Finset.mem_coe] at he ⊢
    rw [Finset.mem_filter, Finset.mem_range] at he
    have m := mod3 (v := e + u.2.val + (2 * k + 2) - u.1.val) (n := 2 * k + 2) (by omega)
    have o := ofsN u (x := (e + u.2.val + (2 * k + 2) - u.1.val) % (2 * k + 2)) m.1
    have key : offs (2 * k + 2) u.1.val u.2.val ((e + u.2.val + (2 * k + 2) - u.1.val) % (2 * k + 2)) = e := by
      omega
    unfold stab
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    show pat u.1.val (offs (2 * k + 2) u.1.val u.2.val ((e + u.2.val + (2 * k + 2) - u.1.val) % (2 * k + 2)))
    rw [key]
    exact he.2
  · intro x _
    apply Fin.ext
    show (offs (2 * k + 2) u.1.val u.2.val x.val + u.2.val + (2 * k + 2) - u.1.val) % (2 * k + 2) = x.val
    have o := ofsN u x.isLt
    have m := mod3 (v := offs (2 * k + 2) u.1.val u.2.val x.val + u.2.val + (2 * k + 2) - u.1.val)
      (n := 2 * k + 2) (by omega)
    have hx2 := x.isLt
    omega
  · intro e he
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at he
    show offs (2 * k + 2) u.1.val u.2.val ((e + u.2.val + (2 * k + 2) - u.1.val) % (2 * k + 2)) = e
    have m := mod3 (v := e + u.2.val + (2 * k + 2) - u.1.val) (n := 2 * k + 2) (by omega)
    have o := ofsN u (x := (e + u.2.val + (2 * k + 2) - u.1.val) % (2 * k + 2)) m.1
    omega

theorem indep_stab (k : ℕ) (u : Fin (k + 1) × Fin (2 * (k + 1))) : CycIndep (stab k u) := by
  intro x hx hx'
  rw [mem_stab] at hx hx'
  have o1 := ofsN u x.isLt
  have o2 := ofsN u (cycSucc x).isLt
  have hc : (cycSucc x).val = (x.val + 1) % (2 * k + 2) := cycSucc_val x
  have hx2 := x.isLt
  have m := mod3 (v := x.val + 1) (n := 2 * k + 2) (by omega)
  omega

/-- `stab` is constant on the classes `{u, γ(u)}`. -/
theorem stab_gam (k : ℕ) (u : Fin (k + 1) × Fin (2 * (k + 1))) : stab k (drumGam (k + 1) u) = stab k u := by
  ext x
  rw [mem_stab, mem_stab]
  have g1 : (drumGam (k + 1) u).1.val = k + 1 - (u.1.val + 1) := rfl
  have g2 : (drumGam (k + 1) u).2.val = (u.2.val + (k + 1)) % (2 * (k + 1)) := rfl
  have hu2 := u.2.isLt
  have m := mod3 (v := u.2.val + (k + 1)) (n := 2 * (k + 1)) (by omega)
  have o1 := ofsN (drumGam (k + 1) u) x.isLt
  have o2 := ofsN u x.isLt
  have hx2 := x.isLt
  constructor <;> intro h <;> omega

/-! ### Double points and injectivity -/

theorem dbl_stab {k : ℕ} (u : Fin (k + 1) × Fin (2 * (k + 1))) (x : Fin (2 * k + 2)) :
    (x ∉ stab k u ∧ cycSucc x ∉ stab k u) ↔
      (offs (2 * k + 2) u.1.val u.2.val x.val = 0 ∨
        offs (2 * k + 2) u.1.val u.2.val x.val = 2 * u.1.val + 1) := by
  rw [mem_stab, mem_stab]
  have o1 := ofsN u x.isLt
  have o2 := ofsN u (cycSucc x).isLt
  have hc : (cycSucc x).val = (x.val + 1) % (2 * k + 2) := cycSucc_val x
  have hx2 := x.isLt
  have m := mod3 (v := x.val + 1) (n := 2 * k + 2) (by omega)
  constructor
  · intro h
    omega
  · intro h
    omega

/-- The point with offset `e` for the vertex `u`. -/
def posAt {k : ℕ} (u : Fin (k + 1) × Fin (2 * (k + 1))) (e : ℕ) : Fin (2 * k + 2) :=
  ⟨(e + u.2.val + (2 * k + 2) - u.1.val) % (2 * k + 2), Nat.mod_lt _ (by omega)⟩

theorem offs_posAt {k : ℕ} (u : Fin (k + 1) × Fin (2 * (k + 1))) {e : ℕ} (he : e < 2 * k + 2) :
    offs (2 * k + 2) u.1.val u.2.val (posAt u e).val = e := by
  have hu1 := u.1.isLt
  have hu2 := u.2.isLt
  have m := mod3 (v := e + u.2.val + (2 * k + 2) - u.1.val) (n := 2 * k + 2) (by omega)
  have o := ofsN u (posAt u e).isLt
  have hv : (posAt u e).val = (e + u.2.val + (2 * k + 2) - u.1.val) % (2 * k + 2) := rfl
  omega

theorem eq_posAt {k : ℕ} (u : Fin (k + 1) × Fin (2 * (k + 1))) {e : ℕ} (he : e < 2 * k + 2)
    (x : Fin (2 * k + 2)) : x = posAt u e ↔ offs (2 * k + 2) u.1.val u.2.val x.val = e := by
  constructor
  · rintro rfl
    exact offs_posAt u he
  · intro h
    apply Fin.ext
    have o1 := ofsN u x.isLt
    have o2 := offs_posAt u he
    have o3 := ofsN u (posAt u e).isLt
    have hx2 := x.isLt
    have hp := (posAt u e).isLt
    omega

theorem eq_iff_offs {k : ℕ} (u : Fin (k + 1) × Fin (2 * (k + 1))) (x y : Fin (2 * k + 2)) :
    x = y ↔ offs (2 * k + 2) u.1.val u.2.val x.val = offs (2 * k + 2) u.1.val u.2.val y.val := by
  constructor
  · rintro rfl
    rfl
  · intro h
    have hy := ofsN u y.isLt
    exact ((eq_posAt u hy.2.2.1 x).mpr h).trans ((eq_posAt u hy.2.2.1 y).mpr rfl).symm

theorem cyc_posAt {k : ℕ} (u : Fin (k + 1) × Fin (2 * (k + 1))) {e : ℕ} (he : e + 1 < 2 * k + 2) :
    cycSucc (posAt u e) = posAt u (e + 1) := by
  rw [eq_posAt u he]
  have o1 := ofsN u (cycSucc (posAt u e)).isLt
  have o2 := offs_posAt u (e := e) (by omega)
  have o3 := ofsN u (posAt u e).isLt
  have hc : (cycSucc (posAt u e)).val = ((posAt u e).val + 1) % (2 * k + 2) := cycSucc_val _
  have hp := (posAt u e).isLt
  have m := mod3 (v := (posAt u e).val + 1) (n := 2 * k + 2) (by omega)
  omega

/-- Moving from `u` to `w` shifts all offsets by `s` when the anchors differ by `s`. -/
theorem offs_eq_shift {k : ℕ} (u w : Fin (k + 1) × Fin (2 * (k + 1))) (x : Fin (2 * k + 2)) (s : ℕ)
    (hs : s < 2 * k + 2)
    (hrel : (u.2.val + w.1.val) % (2 * k + 2) = (w.2.val + u.1.val + s) % (2 * k + 2)) :
    offs (2 * k + 2) w.1.val w.2.val x.val = (offs (2 * k + 2) u.1.val u.2.val x.val + s) % (2 * k + 2) := by
  have o1 := ofsN u x.isLt
  have o2 := ofsN w x.isLt
  have hx := x.isLt
  have m1 := mod3 (v := u.2.val + w.1.val) (n := 2 * k + 2) (by omega)
  have m2 := mod3 (v := w.2.val + u.1.val + s) (n := 2 * k + 2) (by omega)
  have m3 := mod3 (v := offs (2 * k + 2) u.1.val u.2.val x.val + s) (n := 2 * k + 2) (by omega)
  omega

/-- `stab k u = stab k v` only for `v ∈ {u, γ(u)}`. -/
theorem stab_inj {k : ℕ} {u v : Fin (k + 1) × Fin (2 * (k + 1))} (h : stab k u = stab k v) :
    v = u ∨ v = drumGam (k + 1) u := by
  have hu1 := u.1.isLt
  have hu2 := u.2.isLt
  have hv1 := v.1.isLt
  have hv2 := v.2.isLt
  have ms := mod4 (v := 2 * (2 * k + 2) + v.1.val + u.2.val - v.2.val - u.1.val) (n := 2 * k + 2) (by omega)
  obtain ⟨s, hs⟩ : ∃ s, (2 * (2 * k + 2) + v.1.val + u.2.val - v.2.val - u.1.val) % (2 * k + 2) = s := ⟨_, rfl⟩
  rw [hs] at ms
  have hrel : (u.2.val + v.1.val) % (2 * k + 2) = (v.2.val + u.1.val + s) % (2 * k + 2) := by
    have m1 := mod3 (v := u.2.val + v.1.val) (n := 2 * k + 2) (by omega)
    have m2 := mod3 (v := v.2.val + u.1.val + s) (n := 2 * k + 2) (by omega)
    omega
  have hA := (dbl_stab v (posAt u 0)).mp
    (by rw [← h]; exact (dbl_stab u (posAt u 0)).mpr (Or.inl (offs_posAt u (by omega))))
  have hB := (dbl_stab v (posAt u (2 * u.1.val + 1))).mp
    (by rw [← h]; exact (dbl_stab u (posAt u (2 * u.1.val + 1))).mpr (Or.inr (offs_posAt u (by omega))))
  rw [offs_eq_shift u v (posAt u 0) s (by omega) hrel, offs_posAt u (e := 0) (by omega)] at hA
  rw [offs_eq_shift u v (posAt u (2 * u.1.val + 1)) s (by omega) hrel,
    offs_posAt u (e := 2 * u.1.val + 1) (by omega)] at hB
  have mA := mod3 (v := 0 + s) (n := 2 * k + 2) (by omega)
  have mB := mod3 (v := 2 * u.1.val + 1 + s) (n := 2 * k + 2) (by omega)
  have g1 : (drumGam (k + 1) u).1.val = k + 1 - (u.1.val + 1) := rfl
  have g2 : (drumGam (k + 1) u).2.val = (u.2.val + (k + 1)) % (2 * (k + 1)) := rfl
  have mg := mod3 (v := u.2.val + (k + 1)) (n := 2 * (k + 1)) (by omega)
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exfalso
    omega
  · left
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · right
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · exfalso
    omega

/-! ### Edges -/

/-- Adjacent drum vertices have disjoint sets. -/
theorem disj_of_adj {k : ℕ} {u v : Fin (k + 1) × Fin (2 * (k + 1))} (huv : (drum (k + 1)).Adj u v) :
    Disjoint (stab k u) (stab k v) := by
  rw [Finset.disjoint_left]
  intro x hu hv
  rw [mem_stab] at hu hv
  have h := natAdj_of_adj huv
  unfold NatAdj at h
  have o1 := ofsN u x.isLt
  have o2 := ofsN v x.isLt
  have hx2 := x.isLt
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;> omega

set_option maxHeartbeats 4000000 in
/-- The independent `k`-sets disjoint from `stab k u`, for `u` of layer `< k`, are the sets of the neighbours of
`u`. -/
theorem nbr_class {k : ℕ} (hk : 1 ≤ k) (u : Fin (k + 1) × Fin (2 * (k + 1))) (hu : u.1.val < k)
    (S : Finset (Fin (2 * k + 2))) (hS : CycIndep S) (hc : S.card = k) (hd : Disjoint (stab k u) S) :
    ∃ w, (drum (k + 1)).Adj u w ∧ stab k w = S := by
  have hu2 := u.2.isLt
  have hsub : S ⊆ Finset.univ \ stab k u := fun x hx =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hd hx⟩
  have hT : (Finset.univ \ stab k u).card = k + 2 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (stab k u))
    rw [card_stab, Finset.card_univ, Fintype.card_fin] at this
    omega
  have h2 : ((Finset.univ \ stab k u) \ S).card = 2 := by
    have := Finset.card_sdiff_add_card_eq_card hsub
    rw [hc, hT] at this
    omega
  obtain ⟨p, q, hpq, hpqe⟩ := Finset.card_eq_two.mp h2
  have hpq' : ∀ x, (x ∉ stab k u ∧ x ∉ S) ↔ (x = p ∨ x = q) := by
    intro x
    have := Finset.ext_iff.mp hpqe x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at this
    exact this
  have hmem : ∀ x, x ∈ S ↔ (x ∉ stab k u ∧ ¬(x = p) ∧ ¬(x = q)) := by
    intro x
    constructor
    · intro hx
      have h1 : x ∉ stab k u := Finset.disjoint_right.mp hd hx
      refine ⟨h1, fun h => ?_, fun h => ?_⟩
      · have := ((hpq' p).mpr (Or.inl rfl)).2
        rw [h] at hx
        exact this hx
      · have := ((hpq' q).mpr (Or.inr rfl)).2
        rw [h] at hx
        exact this hx
    · rintro ⟨h1, h2, h3⟩
      by_contra h4
      rcases (hpq' x).mp ⟨h1, h4⟩ with h5 | h5
      · exact h2 h5
      · exact h3 h5
  have hpT : p ∉ stab k u := ((hpq' p).mpr (Or.inl rfl)).1
  have hqT : q ∉ stab k u := ((hpq' q).mpr (Or.inr rfl)).1
  obtain ⟨dp, hdp⟩ : ∃ d, offs (2 * k + 2) u.1.val u.2.val p.val = d := ⟨_, rfl⟩
  obtain ⟨dq, hdq⟩ : ∃ d, offs (2 * k + 2) u.1.val u.2.val q.val = d := ⟨_, rfl⟩
  have hdpq : dp ≠ dq := fun h => hpq ((eq_iff_offs u p q).mpr (by rw [hdp, hdq, h]))
  have op := (ofsN u p.isLt).2.2.1
  have oq := (ofsN u q.isLt).2.2.1
  rw [mem_stab] at hpT hqT
  have notin : ∀ e : ℕ, e < 2 * k + 2 →
      ¬((e % 2 = 0 ∧ 2 ≤ e ∧ e ≤ 2 * u.1.val) ∨ (e % 2 = 1 ∧ 2 * u.1.val + 3 ≤ e)) →
      posAt u e ∉ stab k u := by
    intro e he hpe hm
    rw [mem_stab, offs_posAt u he] at hm
    exact hpe hm
  have pair : ∀ e : ℕ, e + 1 < 2 * k + 2 → posAt u e ∉ stab k u → posAt u (e + 1) ∉ stab k u →
      (e = dp ∨ e = dq ∨ e + 1 = dp ∨ e + 1 = dq) := by
    intro e he h0 h1
    have o0 := offs_posAt u (e := e) (by omega)
    have o1 := offs_posAt u he
    by_contra hne
    have hA : posAt u e ∈ S := (hmem _).mpr ⟨h0, fun h => by rw [h] at o0; omega,
      fun h => by rw [h] at o0; omega⟩
    have hB : posAt u (e + 1) ∈ S := (hmem _).mpr ⟨h1, fun h => by rw [h] at o1; omega,
      fun h => by rw [h] at o1; omega⟩
    exact hS _ hA (by rw [cyc_posAt u he]; exact hB)
  have c1 := pair 0 (by omega) (notin 0 (by omega) (by omega)) (notin 1 (by omega) (by omega))
  -- a candidate `w` with offsets shifted by `s`, checked pointwise on offsets
  have key : ∀ (w : Fin (k + 1) × Fin (2 * (k + 1))) (s : ℕ), s < 2 * k + 2 → w ≠ u →
      NatAdj (k + 1) u.1.val u.2.val w.1.val w.2.val →
      (u.2.val + w.1.val) % (2 * k + 2) = (w.2.val + u.1.val + s) % (2 * k + 2) →
      (∀ e : ℕ, e < 2 * k + 2 →
        (((((e + s) % (2 * k + 2)) % 2 = 0 ∧ 2 ≤ (e + s) % (2 * k + 2) ∧ (e + s) % (2 * k + 2) ≤ 2 * w.1.val) ∨
          (((e + s) % (2 * k + 2)) % 2 = 1 ∧ 2 * w.1.val + 3 ≤ (e + s) % (2 * k + 2))) ↔
        (¬((e % 2 = 0 ∧ 2 ≤ e ∧ e ≤ 2 * u.1.val) ∨ (e % 2 = 1 ∧ 2 * u.1.val + 3 ≤ e)) ∧ ¬(e = dp) ∧ ¬(e = dq)))) →
      ∃ w, (drum (k + 1)).Adj u w ∧ stab k w = S := by
    intro w s hs hwu hadj hrel hpt
    refine ⟨w, adj_of_natAdj (Ne.symm hwu) hadj, Finset.ext fun x => ?_⟩
    rw [mem_stab, offs_eq_shift u w x s hs hrel, hmem x, eq_iff_offs u x p, eq_iff_offs u x q, hdp, hdq,
      mem_stab]
    exact hpt _ (ofsN u x.isLt).2.2.1
  rcases Nat.eq_zero_or_pos u.1.val with hi0 | hi0
  · -- layer `0`: the complement of `stab k u` has the offsets `0, 1, 2, 4, …, n - 2`
    have c2 := pair 1 (by omega) (notin 1 (by omega) (by omega)) (notin 2 (by omega) (by omega))
    rcases (by omega : (dp = 1 ∨ dq = 1) ∨ (dp = 0 ∧ dq = 2) ∨ (dp = 2 ∧ dq = 0)) with h1 | h1
    · -- a long edge in layer `0`, to the column `j + d - 1`, where `{dp, dq} = {1, d}` with `d` even
      have hde : (dp + dq) % 2 = 1 ∧ 1 ≤ dp + dq ∧ dp + dq ≤ 2 * k + 1 := by
        rw [hdp] at op
        rw [hdq] at oq
        rw [hdp] at hpT
        rw [hdq] at hqT
        omega
      clear c1 c2 hpT hqT
      obtain ⟨w, hw1, hw2⟩ : ∃ w : Fin (k + 1) × Fin (2 * (k + 1)), w.1.val = 0 ∧
          w.2.val = (u.2.val + dp + dq + (2 * k + 2) - 2) % (2 * (k + 1)) :=
        ⟨(⟨0, by omega⟩, ⟨(u.2.val + dp + dq + (2 * k + 2) - 2) % (2 * (k + 1)), Nat.mod_lt _ (by omega)⟩),
          rfl, rfl⟩
      have mw := mod3 (v := u.2.val + dp + dq + (2 * k + 2) - 2) (n := 2 * (k + 1)) (by omega)
      have ms := mod3 (v := 2 * k + 4 - (dp + dq)) (n := 2 * k + 2) (by omega)
      refine key w ((2 * k + 4 - (dp + dq)) % (2 * k + 2)) ms.1 (fun h => ?_) ?_ ?_ (fun e he => ?_)
      · subst h
        omega
      · unfold NatAdj
        omega
      · have m1 := mod3 (v := u.2.val + w.1.val) (n := 2 * k + 2) (by omega)
        have m2 := mod3 (v := w.2.val + u.1.val + (2 * k + 4 - (dp + dq)) % (2 * k + 2)) (n := 2 * k + 2)
          (by omega)
        omega
      · have me := mod3 (v := e + (2 * k + 4 - (dp + dq)) % (2 * k + 2)) (n := 2 * k + 2) (by omega)
        constructor <;> intro h <;> omega
    · -- the layer step to `(1, j)`
      clear c1 c2 hpT hqT
      obtain ⟨w, hw1, hw2⟩ : ∃ w : Fin (k + 1) × Fin (2 * (k + 1)), w.1.val = 1 ∧ w.2.val = u.2.val :=
        ⟨(⟨1, by omega⟩, u.2), rfl, rfl⟩
      refine key w 1 (by omega) (fun h => ?_) ?_ ?_ (fun e he => ?_)
      · subst h
        omega
      · unfold NatAdj
        omega
      · have m1 := mod3 (v := u.2.val + w.1.val) (n := 2 * k + 2) (by omega)
        have m2 := mod3 (v := w.2.val + u.1.val + 1) (n := 2 * k + 2) (by omega)
        omega
      · have me := mod3 (v := e + 1) (n := 2 * k + 2) (by omega)
        constructor <;> intro h <;> omega
  · -- layer `0 < i < k`: two pairs of consecutive points in the complement
    have c2 := pair (2 * u.1.val + 1) (by omega) (notin _ (by omega) (by omega)) (notin _ (by omega) (by omega))
    rcases (by omega : ((dp = 0 ∨ dq = 0) ∧ (dp = 2 * u.1.val + 1 ∨ dq = 2 * u.1.val + 1)) ∨
        ((dp = 1 ∨ dq = 1) ∧ (dp = 2 * u.1.val + 2 ∨ dq = 2 * u.1.val + 2)) ∨
        ((dp = 0 ∨ dq = 0) ∧ (dp = 2 * u.1.val + 2 ∨ dq = 2 * u.1.val + 2)) ∨
        ((dp = 1 ∨ dq = 1) ∧ (dp = 2 * u.1.val + 1 ∨ dq = 2 * u.1.val + 1))) with h1 | h1 | h1 | h1
    · -- `(i, j - 1)`: offsets shift by `1`
      clear c1 c2 hpT hqT
      obtain ⟨w, hw1, hw2⟩ : ∃ w : Fin (k + 1) × Fin (2 * (k + 1)), w.1.val = u.1.val ∧
          w.2.val = (u.2.val + (2 * k + 2) - 1) % (2 * (k + 1)) :=
        ⟨(u.1, ⟨(u.2.val + (2 * k + 2) - 1) % (2 * (k + 1)), Nat.mod_lt _ (by omega)⟩), rfl, rfl⟩
      have mw := mod3 (v := u.2.val + (2 * k + 2) - 1) (n := 2 * (k + 1)) (by omega)
      refine key w 1 (by omega) (fun h => ?_) ?_ ?_ (fun e he => ?_)
      · subst h
        omega
      · unfold NatAdj
        omega
      · have m1 := mod3 (v := u.2.val + w.1.val) (n := 2 * k + 2) (by omega)
        have m2 := mod3 (v := w.2.val + u.1.val + 1) (n := 2 * k + 2) (by omega)
        omega
      · have me := mod3 (v := e + 1) (n := 2 * k + 2) (by omega)
        constructor <;> intro h <;> omega
    · -- `(i, j + 1)`: offsets shift by `n - 1`
      clear c1 c2 hpT hqT
      obtain ⟨w, hw1, hw2⟩ : ∃ w : Fin (k + 1) × Fin (2 * (k + 1)), w.1.val = u.1.val ∧
          w.2.val = (u.2.val + 1) % (2 * (k + 1)) :=
        ⟨(u.1, ⟨(u.2.val + 1) % (2 * (k + 1)), Nat.mod_lt _ (by omega)⟩), rfl, rfl⟩
      have mw := mod3 (v := u.2.val + 1) (n := 2 * (k + 1)) (by omega)
      refine key w (2 * k + 1) (by omega) (fun h => ?_) ?_ ?_ (fun e he => ?_)
      · subst h
        omega
      · unfold NatAdj
        omega
      · have m1 := mod3 (v := u.2.val + w.1.val) (n := 2 * k + 2) (by omega)
        have m2 := mod3 (v := w.2.val + u.1.val + (2 * k + 1)) (n := 2 * k + 2) (by omega)
        omega
      · have me := mod3 (v := e + (2 * k + 1)) (n := 2 * k + 2) (by omega)
        constructor <;> intro h <;> omega
    · -- `(i + 1, j)`: offsets shift by `1`
      clear c1 c2 hpT hqT
      obtain ⟨w, hw1, hw2⟩ : ∃ w : Fin (k + 1) × Fin (2 * (k + 1)), w.1.val = u.1.val + 1 ∧
          w.2.val = u.2.val :=
        ⟨(⟨u.1.val + 1, by omega⟩, u.2), rfl, rfl⟩
      refine key w 1 (by omega) (fun h => ?_) ?_ ?_ (fun e he => ?_)
      · subst h
        omega
      · unfold NatAdj
        omega
      · have m1 := mod3 (v := u.2.val + w.1.val) (n := 2 * k + 2) (by omega)
        have m2 := mod3 (v := w.2.val + u.1.val + 1) (n := 2 * k + 2) (by omega)
        omega
      · have me := mod3 (v := e + 1) (n := 2 * k + 2) (by omega)
        constructor <;> intro h <;> omega
    · -- `(i - 1, j)`: offsets shift by `n - 1`
      clear c1 c2 hpT hqT
      obtain ⟨w, hw1, hw2⟩ : ∃ w : Fin (k + 1) × Fin (2 * (k + 1)), w.1.val = u.1.val - 1 ∧
          w.2.val = u.2.val :=
        ⟨(⟨u.1.val - 1, by omega⟩, u.2), rfl, rfl⟩
      refine key w (2 * k + 1) (by omega) (fun h => ?_) ?_ ?_ (fun e he => ?_)
      · subst h
        omega
      · unfold NatAdj
        omega
      · have m1 := mod3 (v := u.2.val + w.1.val) (n := 2 * k + 2) (by omega)
        have m2 := mod3 (v := w.2.val + u.1.val + (2 * k + 1)) (n := 2 * k + 2) (by omega)
        omega
      · have me := mod3 (v := e + (2 * k + 1)) (n := 2 * k + 2) (by omega)
        constructor <;> intro h <;> omega

/-! ### Surjectivity -/

/-- An independent set `S` of `C_n` has `n - 2|S|` points `x` with `x` and `x + 1` outside `S`. -/
theorem card_dbl {n : ℕ} (S : Finset (Fin n)) (hS : CycIndep S) :
    (Finset.univ.filter fun x => x ∉ S ∧ cycSucc x ∉ S).card + 2 * S.card = n := by
  have h1 : (Finset.univ.filter fun x : Fin n => cycSucc x ∈ S).card = S.card := by
    apply Finset.card_nbij' cycSucc cycPred
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      exact hx.2
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_filter, cycSucc_cycPred]
      exact ⟨Finset.mem_univ _, hy⟩
    · intro x _
      exact cycPred_cycSucc x
    · intro y _
      exact cycSucc_cycPred y
  have hU : (Finset.univ.filter fun x => x ∉ S ∧ cycSucc x ∉ S) ∪ S ∪
      (Finset.univ.filter fun x : Fin n => cycSucc x ∈ S) = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    tauto
  have d1 : Disjoint (Finset.univ.filter fun x => x ∉ S ∧ cycSucc x ∉ S) S := by
    rw [Finset.disjoint_left]
    intro x hx hxS
    rw [Finset.mem_filter] at hx
    exact hx.2.1 hxS
  have d2 : Disjoint ((Finset.univ.filter fun x => x ∉ S ∧ cycSucc x ∉ S) ∪ S)
      (Finset.univ.filter fun x : Fin n => cycSucc x ∈ S) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.mem_filter] at hx'
    rcases Finset.mem_union.mp hx with h | h
    · rw [Finset.mem_filter] at h
      exact h.2.2 hx'.2
    · exact hS x h hx'.2
  have := congrArg Finset.card hU
  rw [Finset.card_union_eq_card_add_card.mpr d2, Finset.card_union_eq_card_add_card.mpr d1, Finset.card_univ,
    Fintype.card_fin, h1] at this
  omega

theorem iter_cycSucc_val {n : ℕ} (α : Fin n) (t : ℕ) : (cycSucc^[t] α).val = (α.val + t) % n := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt α.isLt]
  | succ t ih =>
    rw [Function.iterate_succ_apply', cycSucc_val, ih, Nat.mod_add_mod, Nat.add_assoc]

/-- Two independent sets with the same double points, at least one of which exists, are equal. -/
theorem eq_of_dbl {n : ℕ} {S U : Finset (Fin n)} (hS : CycIndep S) (hU : CycIndep U)
    (hD : ∀ x, (x ∉ S ∧ cycSucc x ∉ S) ↔ (x ∉ U ∧ cycSucc x ∉ U)) (α : Fin n)
    (hα : α ∉ S ∧ cycSucc α ∉ S) : S = U := by
  have key : ∀ t, (cycSucc^[t] α ∈ S ↔ cycSucc^[t] α ∈ U) := by
    intro t
    induction t with
    | zero =>
      show α ∈ S ↔ α ∈ U
      exact ⟨fun h => absurd h hα.1, fun h => absurd h ((hD α).mp hα).1⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      by_cases hy : cycSucc^[t] α ∉ S ∧ cycSucc (cycSucc^[t] α) ∉ S
      · have hy' := (hD _).mp hy
        exact ⟨fun h => absurd h hy.2, fun h => absurd h hy'.2⟩
      · have hy' : ¬(cycSucc^[t] α ∉ U ∧ cycSucc (cycSucc^[t] α) ∉ U) := fun h => hy ((hD _).mpr h)
        have s1 := hS (cycSucc^[t] α)
        have u1 := hU (cycSucc^[t] α)
        tauto
  ext x
  have hα' := α.isLt
  have hx := x.isLt
  have m1 := mod3 (v := x.val + n - α.val) (n := n) (by omega)
  have m2 := mod3 (v := α.val + (x.val + n - α.val) % n) (n := n) (by omega)
  have e : cycSucc^[(x.val + n - α.val) % n] α = x := by
    apply Fin.ext
    rw [iter_cycSucc_val]
    omega
  rw [← e]
  exact key _

/-- The two double points of an independent set with exactly two of them are at odd distance (for even `n`). -/
theorem dbl_parity {n : ℕ} (hn2 : n % 2 = 0) {S : Finset (Fin n)} (hS : CycIndep S) {α β : Fin n}
    (hαβ : α ≠ β) (hD : ∀ x, (x ∉ S ∧ cycSucc x ∉ S) ↔ (x = α ∨ x = β)) :
    ((β.val + n - α.val) % n) % 2 = 1 := by
  have hα := α.isLt
  have hβ := β.isLt
  have hne : α.val ≠ β.val := fun h => hαβ (Fin.ext h)
  have mL := mod3 (v := β.val + n - α.val) (n := n) (by omega)
  have claim : ∀ t, t < (β.val + n - α.val) % n → (cycSucc^[t + 1] α ∈ S ↔ t % 2 = 1) := by
    intro t
    induction t with
    | zero =>
      intro _
      have h0 := (hD α).mpr (Or.inl rfl)
      show cycSucc α ∈ S ↔ 0 % 2 = 1
      exact ⟨fun h => absurd h h0.2, fun h => absurd h (by omega)⟩
    | succ t ih =>
      intro ht
      have ih' := ih (by omega)
      rw [Function.iterate_succ_apply']
      have hy := iter_cycSucc_val α (t + 1)
      have my := mod3 (v := α.val + (t + 1)) (n := n) (by omega)
      have hyD : ¬(cycSucc^[t + 1] α ∉ S ∧ cycSucc (cycSucc^[t + 1] α) ∉ S) := by
        rw [hD]
        rintro (h | h)
        · have := congrArg Fin.val h
          omega
        · have := congrArg Fin.val h
          omega
      have s1 := hS (cycSucc^[t + 1] α)
      by_cases hm : cycSucc^[t + 1] α ∈ S
      · have h1 := s1 hm
        have h2 := ih'.mp hm
        exact ⟨fun h => absurd h h1, fun h => absurd h (by omega)⟩
      · have h3 : cycSucc (cycSucc^[t + 1] α) ∈ S := by
          by_contra h4
          exact hyD ⟨hm, h4⟩
        have h5 : ¬(t % 2 = 1) := fun h => hm (ih'.mpr h)
        exact ⟨fun _ => by omega, fun _ => h3⟩
  have hc := claim ((β.val + n - α.val) % n - 1) (by omega)
  have hβ' : cycSucc^[(β.val + n - α.val) % n - 1 + 1] α = β := by
    apply Fin.ext
    rw [iter_cycSucc_val]
    have m2 := mod3 (v := α.val + ((β.val + n - α.val) % n - 1 + 1)) (n := n) (by omega)
    omega
  rw [hβ'] at hc
  have hβS := ((hD β).mpr (Or.inr rfl)).1
  have h6 : ¬(((β.val + n - α.val) % n - 1) % 2 = 1) := fun h => hβS (hc.mpr h)
  omega

/-- Every independent `k`-set of `C_{2k+2}` is `stab k u` for some drum vertex `u`. -/
theorem stab_surj {k : ℕ} (S : Finset (Fin (2 * k + 2))) (hS : CycIndep S) (hc : S.card = k) :
    ∃ u : Fin (k + 1) × Fin (2 * (k + 1)), stab k u = S := by
  have hD2 := card_dbl S hS
  rw [hc] at hD2
  obtain ⟨α, β, hαβ, hDe⟩ := Finset.card_eq_two.mp
    (by omega : (Finset.univ.filter fun x => x ∉ S ∧ cycSucc x ∉ S).card = 2)
  have hD : ∀ x, (x ∉ S ∧ cycSucc x ∉ S) ↔ (x = α ∨ x = β) := by
    intro x
    have := Finset.ext_iff.mp hDe x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at this
    exact this
  have hpar := dbl_parity (by omega) hS hαβ hD
  have hα := α.isLt
  have hβ := β.isLt
  have hne : α.val ≠ β.val := fun h => hαβ (Fin.ext h)
  have mL := mod3 (v := β.val + (2 * k + 2) - α.val) (n := 2 * k + 2) (by omega)
  have hi : ((β.val + (2 * k + 2) - α.val) % (2 * k + 2) - 1) / 2 < k + 1 := by omega
  obtain ⟨u, hu1, hu2⟩ : ∃ u : Fin (k + 1) × Fin (2 * (k + 1)),
      u.1.val = ((β.val + (2 * k + 2) - α.val) % (2 * k + 2) - 1) / 2 ∧
      u.2.val = (α.val + ((β.val + (2 * k + 2) - α.val) % (2 * k + 2) - 1) / 2) % (2 * (k + 1)) :=
    ⟨(⟨((β.val + (2 * k + 2) - α.val) % (2 * k + 2) - 1) / 2, hi⟩,
      ⟨(α.val + ((β.val + (2 * k + 2) - α.val) % (2 * k + 2) - 1) / 2) % (2 * (k + 1)),
        Nat.mod_lt _ (by omega)⟩), rfl, rfl⟩
  have mu := mod3 (v := α.val + ((β.val + (2 * k + 2) - α.val) % (2 * k + 2) - 1) / 2)
    (n := 2 * (k + 1)) (by omega)
  refine ⟨u, (eq_of_dbl hS (indep_stab k u) (fun x => ?_) α ((hD α).mpr (Or.inl rfl))).symm⟩
  rw [hD x, dbl_stab u x, Fin.ext_iff, Fin.ext_iff]
  have o := ofsN u x.isLt
  have hx := x.isLt
  constructor <;> intro h <;> omega

/-! ### The isomorphism -/

/-- `Φ`: the class of `u` ↦ `stab k u`. -/
def Phi (k : ℕ) : Quotient (drumSetoid (k + 1)) → SGVert (2 * k + 2) k :=
  Quotient.lift (fun u => (⟨stab k u, card_stab k u, indep_stab k u⟩ : SGVert (2 * k + 2) k)) (by
    intro u v huv
    have h : v = u ∨ v = drumGam (k + 1) u := huv
    rcases h with rfl | rfl
    · rfl
    · exact Subtype.ext (stab_gam k u).symm)

theorem Phi_mk (k : ℕ) (u : Fin (k + 1) × Fin (2 * (k + 1))) :
    (Phi k (Quotient.mk (drumSetoid (k + 1)) u)).1 = stab k u :=
  rfl

theorem Phi_injective (k : ℕ) : Function.Injective (Phi k) := by
  intro p q h
  obtain ⟨u, rfl⟩ := Quotient.exists_rep p
  obtain ⟨v, rfl⟩ := Quotient.exists_rep q
  have h' : stab k u = stab k v := by
    rw [← Phi_mk, ← Phi_mk, h]
  apply Quotient.sound
  show v = u ∨ v = drumGam (k + 1) u
  exact stab_inj h'

theorem Phi_surjective (k : ℕ) : Function.Surjective (Phi k) := by
  intro S
  obtain ⟨u, hu⟩ := stab_surj S.1 S.2.2 S.2.1
  exact ⟨Quotient.mk _ u, Subtype.ext hu⟩

theorem sg_adj {n k : ℕ} (U W : SGVert n k) : (SG n k).Adj U W ↔ U ≠ W ∧ Disjoint U.1 W.1 :=
  Iff.rfl

theorem Phi_adj {k : ℕ} (hk : 1 ≤ k) (p q : Quotient (drumSetoid (k + 1))) :
    (SG (2 * k + 2) k).Adj (Phi k p) (Phi k q) ↔ (reducedDrum (k + 1)).Adj p q := by
  obtain ⟨u, rfl⟩ := Quotient.exists_rep p
  obtain ⟨v, rfl⟩ := Quotient.exists_rep q
  rw [sg_adj, reducedDrum, SimpleGraph.fromRel_adj, Phi_mk, Phi_mk]
  constructor
  · rintro ⟨hne, hdis⟩
    refine ⟨fun h => hne (by rw [h]), Or.inl ?_⟩
    obtain ⟨u', hu'1, hu'2, hu'3⟩ : ∃ u' : Fin (k + 1) × Fin (2 * (k + 1)), u'.1.val < k ∧
        stab k u' = stab k u ∧ Quotient.mk (drumSetoid (k + 1)) u' = Quotient.mk (drumSetoid (k + 1)) u := by
      by_cases hl : u.1.val < k
      · exact ⟨u, hl, rfl, rfl⟩
      · refine ⟨drumGam (k + 1) u, ?_, stab_gam k u, Quotient.sound ?_⟩
        · have g1 : (drumGam (k + 1) u).1.val = k + 1 - (u.1.val + 1) := rfl
          have := u.1.isLt
          omega
        · show u = drumGam (k + 1) u ∨ u = drumGam (k + 1) (drumGam (k + 1) u)
          exact Or.inr (drumGam_drumGam (k + 1) u).symm
    obtain ⟨w, hw, hws⟩ := nbr_class hk u' hu'1 (stab k v) (indep_stab k v) (card_stab k v)
      (by rw [hu'2]; exact hdis)
    have hwv : Quotient.mk (drumSetoid (k + 1)) w = Quotient.mk (drumSetoid (k + 1)) v :=
      Phi_injective k (Subtype.ext hws)
    exact ⟨u', w, hu'3, hwv, hw⟩
  · rintro ⟨hne, ⟨a, b, ha, hb, hab⟩ | ⟨a, b, ha, hb, hab⟩⟩
    · have hda := disj_of_adj hab
      have e1 : stab k a = stab k u := by rw [← Phi_mk, ← Phi_mk, ha]
      have e2 : stab k b = stab k v := by rw [← Phi_mk, ← Phi_mk, hb]
      refine ⟨fun h => hne (Phi_injective k h), ?_⟩
      rw [← e1, ← e2]
      exact hda
    · have hda := disj_of_adj hab
      have e1 : stab k a = stab k v := by rw [← Phi_mk, ← Phi_mk, ha]
      have e2 : stab k b = stab k u := by rw [← Phi_mk, ← Phi_mk, hb]
      refine ⟨fun h => hne (Phi_injective k h), ?_⟩
      rw [← e1, ← e2]
      exact hda.symm

/-- The isomorphism `D'_{k+1} ≃ SG(2k+2,k)` for `k ≥ 1`. -/
noncomputable def drumIso (k : ℕ) (hk : 1 ≤ k) : reducedDrum (k + 1) ≃g SG (2 * k + 2) k where
  toEquiv := Equiv.ofBijective (Phi k) ⟨Phi_injective k, Phi_surjective k⟩
  map_rel_iff' := fun {p q} => Phi_adj hk p q

/-- **Theorem 2.1 of the note** (Simonyi and Tardos, Theorem 4): `SG(2k+2,k) ≅ D'_{k+1}` for every `k ≥ 1`. -/
theorem st : stmt_st :=
  fun k hk => ⟨(drumIso k hk).symm⟩

/-- **Theorem 1.1 of the note for every `k ≥ 1`**, with no named input: `D(SG(2k+2,k)) = ⌈3k/4⌉`. -/
theorem thm11_all : stmt_thm11_all :=
  fun k hk => thm11 k hk (st k hk)

end SGDiam
