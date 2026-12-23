import SGCrit.Basic
import Mathlib.Combinatorics.Colex

/-!
# The vertices of `SG(n,k)` as bitmasks

A vertex `S` of `SG(n,k)` is encoded by its bitmask `maskOf S = ∑_{i ∈ S} 2^i`; `ofMask n m` decodes a bitmask.
`pathGen n k` lists the bitmasks of the `k`-subsets of `{0, …, n-1}` with no two consecutive elements, and
`sgMasks n k` keeps those that do not contain both `0` and `n - 1`. `mem_sgMasks` shows that every vertex of
`SG(n,k)` occurs, and `vtx` decodes every entry to a vertex of `SG(n,k)` with that bitmask.
-/

namespace SGDiam

open SGCrit

/-- The bitmask `∑_{i ∈ S} 2^i` of `S ⊆ Fin n`. -/
def maskOf {n : ℕ} (S : Finset (Fin n)) : ℕ := ∑ i ∈ S.map Fin.valEmbedding, 2 ^ i

theorem testBit_sum_two_pow (T : Finset ℕ) (j : ℕ) : (∑ i ∈ T, 2 ^ i).testBit j = true ↔ j ∈ T := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]

theorem testBit_maskOf {n : ℕ} (S : Finset (Fin n)) (j : ℕ) :
    (maskOf S).testBit j = true ↔ ∃ i ∈ S, i.val = j := by
  unfold maskOf
  rw [testBit_sum_two_pow, Finset.mem_map]
  exact Iff.rfl

theorem maskOf_and_eq_zero {n : ℕ} {S T : Finset (Fin n)} (h : Disjoint S T) :
    maskOf S &&& maskOf T = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hs : (maskOf S).testBit j = true
  · by_cases ht : (maskOf T).testBit j = true
    · exfalso
      obtain ⟨x, hx, hxj⟩ := (testBit_maskOf S j).mp hs
      obtain ⟨y, hy, hyj⟩ := (testBit_maskOf T j).mp ht
      have hxy : x = y := Fin.ext (hxj.trans hyj.symm)
      exact Finset.disjoint_left.mp h hx (hxy ▸ hy)
    · simp [hs, ht]
  · simp [hs]

/-- The subset of `Fin n` given by the bits of `m`. -/
def ofMask (n m : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => m.testBit i.val = true)

theorem mem_ofMask {n m : ℕ} {i : Fin n} : i ∈ ofMask n m ↔ m.testBit i.val = true := by
  simp only [ofMask, Finset.mem_filter, Finset.mem_univ, true_and]

/-- No two consecutive elements (as a subset of `ℕ`). -/
def NoTwoConsec (T : Finset ℕ) : Prop := ∀ i ∈ T, i + 1 ∉ T

/-- The bitmasks of the `k`-subsets of `{0, …, n-1}` with no two consecutive elements. -/
def pathGen : ℕ → ℕ → List ℕ
  | _, 0 => [0]
  | 0, _ + 1 => []
  | 1, k + 1 => if k = 0 then [1] else []
  | n + 2, k + 1 => pathGen (n + 1) (k + 1) ++ (pathGen n k).map (· + 2 ^ (n + 1))

/-- Every `k`-subset of `{0, …, n-1}` with no two consecutive elements occurs in `pathGen n k`. -/
theorem mem_pathGen : ∀ (n k : ℕ) (T : Finset ℕ), T ⊆ Finset.range n → T.card = k → NoTwoConsec T →
    (∑ i ∈ T, 2 ^ i) ∈ pathGen n k
  | _, 0, T, _, hk, _ => by
      rw [Finset.card_eq_zero.mp hk]
      simp [pathGen]
  | 0, k + 1, T, hT, hk, _ => by
      exfalso
      have hT0 : T = ∅ := Finset.subset_empty.mp (by simpa using hT)
      rw [hT0] at hk
      simp at hk
  | 1, k + 1, T, hT, hk, _ => by
      have hcard := Finset.card_le_card hT
      rw [Finset.card_range, hk] at hcard
      have hk0 : k = 0 := by omega
      subst hk0
      have hT0 : T = {0} :=
        Finset.eq_of_subset_of_card_le (by simpa using hT) (by rw [hk, Finset.card_singleton])
      subst hT0
      simp [pathGen]
  | n + 2, k + 1, T, hT, hk, hI => by
      by_cases h : n + 1 ∈ T
      · have hn : n ∉ T := fun hn => hI n hn h
        have hT' : T.erase (n + 1) ⊆ Finset.range n := by
          intro x hx
          rw [Finset.mem_erase] at hx
          have hx2 := hT hx.2
          rw [Finset.mem_range] at hx2 ⊢
          have hxn : x ≠ n := fun e => hn (e ▸ hx.2)
          omega
        have hk' : (T.erase (n + 1)).card = k := by
          rw [Finset.card_erase_of_mem h, hk]
          rfl
        have hI' : NoTwoConsec (T.erase (n + 1)) := fun i hi hi1 =>
          hI i (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hi1)
        have ih := mem_pathGen n k _ hT' hk' hI'
        rw [pathGen, List.mem_append, List.mem_map]
        right
        refine ⟨_, ih, ?_⟩
        rw [← Finset.sum_erase_add T _ h]
      · have hT' : T ⊆ Finset.range (n + 1) := by
          intro x hx
          have hx2 := hT hx
          rw [Finset.mem_range] at hx2 ⊢
          have hxn : x ≠ n + 1 := fun e => h (e ▸ hx)
          omega
        have ih := mem_pathGen (n + 1) (k + 1) T hT' hk hI
        rw [pathGen, List.mem_append]
        exact Or.inl ih

/-- Every entry of `pathGen n k` is the bitmask of a `k`-subset of `{0, …, n-1}` with no two consecutive
elements. -/
theorem pathGen_sound : ∀ (n k m : ℕ), m ∈ pathGen n k →
    ∃ T : Finset ℕ, T ⊆ Finset.range n ∧ T.card = k ∧ NoTwoConsec T ∧ m = ∑ i ∈ T, 2 ^ i
  | _, 0, m, h => by
      simp only [pathGen, List.mem_singleton] at h
      subst h
      exact ⟨∅, Finset.empty_subset _, rfl, fun i hi => by simp at hi, by simp⟩
  | 0, k + 1, m, h => by simp [pathGen] at h
  | 1, k + 1, m, h => by
      simp only [pathGen] at h
      split_ifs at h with hk
      · subst hk
        simp only [List.mem_singleton] at h
        subst h
        exact ⟨{0}, by simp, rfl, fun i hi hi1 => by simp at hi hi1, by simp⟩
      · simp at h
  | n + 2, k + 1, m, h => by
      rw [pathGen, List.mem_append, List.mem_map] at h
      rcases h with h | ⟨a, ha, rfl⟩
      · obtain ⟨T, hT, hk, hI, rfl⟩ := pathGen_sound (n + 1) (k + 1) m h
        refine ⟨T, fun x hx => ?_, hk, hI, rfl⟩
        have hx2 := hT hx
        rw [Finset.mem_range] at hx2 ⊢
        omega
      · obtain ⟨T, hT, hk, hI, rfl⟩ := pathGen_sound n k a ha
        have hnT : n + 1 ∉ T := fun h => by
          have h2 := hT h
          rw [Finset.mem_range] at h2
          omega
        refine ⟨insert (n + 1) T, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rw [Finset.mem_insert] at hx
          rw [Finset.mem_range]
          rcases hx with rfl | hx
          · omega
          · have h2 := hT hx
            rw [Finset.mem_range] at h2
            omega
        · rw [Finset.card_insert_of_notMem hnT, hk]
        · intro i hi hi1
          rw [Finset.mem_insert] at hi hi1
          rcases hi with rfl | hi
          · rcases hi1 with h1 | h1
            · omega
            · have h2 := hT h1
              rw [Finset.mem_range] at h2
              omega
          · rcases hi1 with h1 | h1
            · have h2 := hT hi
              rw [Finset.mem_range] at h2
              omega
            · exact hI i hi h1
        · rw [Finset.sum_insert hnT, add_comm]

/-- The bitmasks of the vertices of `SG(n,k)`. -/
def sgMasks (n k : ℕ) : List ℕ :=
  (pathGen n k).filter (fun m => !(m.testBit 0 && m.testBit (n - 1)))

/-- Every vertex of `SG(n,k)` occurs in `sgMasks n k`. -/
theorem mem_sgMasks {n k : ℕ} (U : SGVert n k) : maskOf U.1 ∈ sgMasks n k := by
  unfold sgMasks
  rw [List.mem_filter]
  have hTn : U.1.map Fin.valEmbedding ⊆ Finset.range n := by
    intro x hx
    rw [Finset.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact Finset.mem_range.mpr i.isLt
  have hI : NoTwoConsec (U.1.map Fin.valEmbedding) := by
    intro x hx hx1
    rw [Finset.mem_map] at hx hx1
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨i', hi', hi'v⟩ := hx1
    have hlt : i.val + 1 < n := by
      have := i'.isLt
      simp only [Fin.valEmbedding_apply] at hi'v
      omega
    have hs : (cycSucc i).val = i.val + 1 := cycSucc_val_of_lt hlt
    have heq : cycSucc i = i' := by
      apply Fin.ext
      simp only [Fin.valEmbedding_apply] at hi'v
      omega
    exact U.2.2 i hi (heq ▸ hi')
  refine ⟨mem_pathGen n k _ hTn (by rw [Finset.card_map, U.2.1]) hI, ?_⟩
  -- not both `0` and `n - 1`
  rw [Bool.not_eq_true']
  by_contra hc
  simp only [Bool.not_eq_false, Bool.and_eq_true] at hc
  obtain ⟨h0, hn⟩ := hc
  obtain ⟨a, ha, ha0⟩ := (testBit_maskOf U.1 0).mp h0
  obtain ⟨b, hb, hbn⟩ := (testBit_maskOf U.1 (n - 1)).mp hn
  have hbn' := b.isLt
  have hs : (cycSucc b).val = 0 := cycSucc_val_of_eq (by omega)
  have heq : cycSucc b = a := Fin.ext (by omega)
  exact U.2.2 b hb (heq ▸ ha)

/-- Every entry of `sgMasks n k` decodes to a vertex of `SG(n,k)` with that bitmask. -/
theorem sgMasks_sound {n k m : ℕ} (h : m ∈ sgMasks n k) :
    (ofMask n m).card = k ∧ CycIndep (ofMask n m) ∧ maskOf (ofMask n m) = m := by
  unfold sgMasks at h
  rw [List.mem_filter] at h
  obtain ⟨hm, hc⟩ := h
  obtain ⟨T, hT, hk, hI, rfl⟩ := pathGen_sound n k m hm
  have hmap : (ofMask n (∑ i ∈ T, 2 ^ i)).map Fin.valEmbedding = T := by
    ext x
    rw [Finset.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [mem_ofMask, testBit_sum_two_pow] at hi
      exact hi
    · intro hx
      have hxn : x < n := Finset.mem_range.mp (hT hx)
      refine ⟨⟨x, hxn⟩, ?_, rfl⟩
      rw [mem_ofMask, testBit_sum_two_pow]
      exact hx
  refine ⟨by rw [← Finset.card_map Fin.valEmbedding, hmap, hk], ?_, by rw [maskOf, hmap]⟩
  intro i hi hsi
  rw [mem_ofMask, testBit_sum_two_pow] at hi hsi
  have hin := i.isLt
  by_cases hlt : i.val + 1 < n
  · have hs : (cycSucc i).val = i.val + 1 := cycSucc_val_of_lt hlt
    rw [hs] at hsi
    exact hI _ hi hsi
  · have hs : (cycSucc i).val = 0 := cycSucc_val_of_eq (by omega)
    rw [hs] at hsi
    have hiv : i.val = n - 1 := by omega
    rw [hiv] at hi
    have h0 : (∑ i ∈ T, 2 ^ i).testBit 0 = true := (testBit_sum_two_pow T 0).mpr hsi
    have hn : (∑ i ∈ T, 2 ^ i).testBit (n - 1) = true := (testBit_sum_two_pow T (n - 1)).mpr hi
    rw [h0, hn] at hc
    simp at hc

/-- The vertex of `SG(n,k)` with bitmask `m ∈ sgMasks n k`. -/
def vtx {n k m : ℕ} (h : m ∈ sgMasks n k) : SGVert n k :=
  ⟨ofMask n m, (sgMasks_sound h).1, (sgMasks_sound h).2.1⟩

theorem maskOf_vtx {n k m : ℕ} (h : m ∈ sgMasks n k) : maskOf (vtx h).1 = m := (sgMasks_sound h).2.2

theorem ofMask_maskOf {n : ℕ} (S : Finset (Fin n)) : ofMask n (maskOf S) = S := by
  ext i
  rw [mem_ofMask, testBit_maskOf]
  constructor
  · rintro ⟨j, hj, hji⟩
    rwa [show i = j from Fin.ext hji.symm]
  · intro h
    exact ⟨i, h, rfl⟩

/-- Every vertex is the decoding of its bitmask. -/
theorem vtx_maskOf {n k : ℕ} (U : SGVert n k) : vtx (mem_sgMasks U) = U :=
  Subtype.ext (ofMask_maskOf U.1)

end SGDiam
