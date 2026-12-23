import SGDiam.Gen
import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Single-source breadth-first search on `SG(n,k)` with bitsets, and its soundness

`L = sgMasks n k` is the list of vertex bitmasks; vertices are referred to by their index in `L`, and sets of
vertices are bitsets over indices. `adjLists L` holds one adjacency bitset per index, and
`reach (adjLists L) s t` is the bitset of the indices within distance `t` of index `s` (`reach_spec`,
`edist_le_iff`). The functions are written with `Nat.beq`, `Nat.lor`, `cond` and halving, which the kernel
evaluates cheaply.
-/

namespace SGDiam

open SGCrit

/-! ### Bitset helpers -/

theorem testBit_lor (a b i : ℕ) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) :=
  Nat.testBit_or a b i

theorem testBit_horner_zero (a : ℕ) (b : Bool) : (2 * a + cond b 1 0).testBit 0 = b := by
  rw [Nat.testBit_zero]
  cases b
  · show decide ((2 * a + 0) % 2 = 1) = false
    rw [decide_eq_false_iff_not]
    omega
  · show decide ((2 * a + 1) % 2 = 1) = true
    rw [decide_eq_true_eq]
    omega

theorem testBit_horner_succ (a : ℕ) (b : Bool) (j : ℕ) :
    (2 * a + cond b 1 0).testBit (j + 1) = a.testBit j := by
  rw [Nat.testBit_add_one]
  congr 1
  cases b
  · show (2 * a + 0) / 2 = a
    omega
  · show (2 * a + 1) / 2 = a
    omega

/-- `bitsOf p L`: bit `j` is set iff `p (L[j]) = true`. -/
def bitsOf (p : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2 * bitsOf p xs + cond (p x) 1 0

theorem testBit_bitsOf (p : ℕ → Bool) : ∀ (L : List ℕ) (l : ℕ),
    (bitsOf p L).testBit l = true ↔ ∃ x, L[l]? = some x ∧ p x = true
  | [], l => by simp [bitsOf]
  | x :: xs, 0 => by
    rw [bitsOf, testBit_horner_zero]
    simp
  | x :: xs, l + 1 => by
    rw [bitsOf, testBit_horner_succ, testBit_bitsOf p xs l]
    simp

/-- `orSel R cur`: the bitwise or of the entries `cur[j]` for which bit `j` of `R` is set. -/
def orSel : ℕ → List ℕ → ℕ
  | _, [] => 0
  | R, x :: xs => Nat.lor (cond (Nat.beq (R % 2) 1) x 0) (orSel (R / 2) xs)

theorem testBit_orSel : ∀ (cur : List ℕ) (R l : ℕ),
    (orSel R cur).testBit l = true ↔ ∃ j x, cur[j]? = some x ∧ R.testBit j = true ∧ x.testBit l = true
  | [], R, l => by simp [orSel]
  | x :: xs, R, l => by
    rw [orSel, testBit_lor, Bool.or_eq_true, testBit_orSel xs (R / 2) l]
    constructor
    · rintro (h | ⟨j, y, hy, hR, hyl⟩)
      · cases hb : Nat.beq (R % 2) 1
        · rw [hb] at h
          simp at h
        · rw [hb] at h
          refine ⟨0, x, rfl, ?_, h⟩
          rw [Nat.beq_eq] at hb
          rw [Nat.testBit_zero, decide_eq_true_eq]
          exact hb
      · refine ⟨j + 1, y, by simpa using hy, ?_, hyl⟩
        rw [Nat.testBit_add_one]
        exact hR
    · rintro ⟨j, y, hy, hR, hyl⟩
      cases j with
      | zero =>
        left
        rw [List.getElem?_cons_zero] at hy
        obtain rfl := Option.some.inj hy
        rw [Nat.testBit_zero, decide_eq_true_eq] at hR
        have hb : Nat.beq (R % 2) 1 = true := by
          rw [Nat.beq_eq]
          exact hR
        rw [hb]
        exact hyl
      | succ j =>
        right
        rw [List.getElem?_cons_succ] at hy
        rw [Nat.testBit_add_one] at hR
        exact ⟨j, y, hy, hR, hyl⟩

/-- Membership in a list of numbers, with `Nat.beq`. -/
def memNat (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => Nat.beq x y || memNat x ys

theorem memNat_iff (x : ℕ) : ∀ L : List ℕ, memNat x L = true ↔ x ∈ L
  | [] => by simp [memNat]
  | y :: ys => by
    rw [memNat, Bool.or_eq_true, Nat.beq_eq, memNat_iff x ys, List.mem_cons]

/-- `incr L`: the list `L` is strictly increasing. -/
def incr : List ℕ → Bool
  | x :: y :: rest => Nat.blt x y && incr (y :: rest)
  | _ => true

theorem pairwise_of_incr : ∀ {L : List ℕ}, incr L = true → L.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [x], _ => List.pairwise_singleton _ x
  | x :: y :: rest, h => by
    rw [incr, Bool.and_eq_true, Nat.blt_eq] at h
    have ih := pairwise_of_incr h.2
    refine List.Pairwise.cons (fun z hz => ?_) ih
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans h.1 (List.rel_of_pairwise_cons ih hz)

theorem nodup_of_incr {L : List ℕ} (h : incr L = true) : L.Nodup :=
  (pairwise_of_incr h).imp (fun h => ne_of_lt h)

/-! ### Adjacency rows and breadth-first search -/

/-- Adjacency rows: bit `l` of entry `i` is set iff `L[i]` and `L[l]` are disjoint. -/
def adjLists (L : List ℕ) : List ℕ := L.map (fun m => bitsOf (fun x => Nat.beq (m &&& x) 0) L)

theorem adjLists_getElem? {L : List ℕ} {j x : ℕ} (h : (adjLists L)[j]? = some x) :
    ∃ mj, L[j]? = some mj ∧ x = bitsOf (fun y => Nat.beq (mj &&& y) 0) L := by
  rw [adjLists, List.getElem?_map] at h
  cases hj : L[j]? with
  | none =>
    rw [hj] at h
    simp at h
  | some mj =>
    rw [hj] at h
    exact ⟨mj, rfl, (Option.some.inj h).symm⟩

theorem adjLists_getElem {L : List ℕ} {j mj : ℕ} (h : L[j]? = some mj) :
    (adjLists L)[j]? = some (bitsOf (fun y => Nat.beq (mj &&& y) 0) L) := by
  rw [adjLists, List.getElem?_map, h]
  rfl

theorem testBit_adjRow {L : List ℕ} {mj l ml : ℕ} (hl : L[l]? = some ml) :
    (bitsOf (fun y => Nat.beq (mj &&& y) 0) L).testBit l = true ↔ mj &&& ml = 0 := by
  rw [testBit_bitsOf]
  constructor
  · rintro ⟨y, hy, hb⟩
    rw [hl] at hy
    obtain rfl := Option.some.inj hy
    rw [Nat.beq_eq] at hb
    exact hb
  · intro h
    exact ⟨ml, hl, by rw [Nat.beq_eq]; exact h⟩

/-- Breadth-first search from index `s`: `reach A s t` is the bitset of indices reached in at most `t` steps,
`reach A s (t+1) = reach A s t ∪ ⋃_{j ∈ reach A s t} A[j]`. -/
def reach (A : List ℕ) (s : ℕ) : ℕ → ℕ
  | 0 => 2 ^ s
  | t + 1 => Nat.lor (reach A s t) (orSel (reach A s t) A)

/-! ### Soundness -/

theorem vtx_congr {n k m m' : ℕ} (h : m ∈ sgMasks n k) (h' : m' ∈ sgMasks n k) (e : m = m') :
    vtx h = vtx h' := by
  subst e
  rfl

theorem vtx_inj {n k m m' : ℕ} (h : m ∈ sgMasks n k) (h' : m' ∈ sgMasks n k) (e : vtx h = vtx h') : m = m' := by
  rw [← maskOf_vtx h, ← maskOf_vtx h', e]

/-- Adjacency of decoded vertices is disjointness of bitmasks (for `k ≥ 1`). -/
theorem adj_vtx_iff {n k m m' : ℕ} (hk : 1 ≤ k) (h : m ∈ sgMasks n k) (h' : m' ∈ sgMasks n k) :
    (SG n k).Adj (vtx h) (vtx h') ↔ m &&& m' = 0 := by
  constructor
  · rintro ⟨-, hd⟩
    have := maskOf_and_eq_zero hd
    rwa [maskOf_vtx, maskOf_vtx] at this
  · intro hz
    have hd : Disjoint (vtx h).1 (vtx h').1 := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      have hb : (m &&& m').testBit x.val = true := by
        rw [Nat.testBit_and, Bool.and_eq_true]
        exact ⟨mem_ofMask.mp hx, mem_ofMask.mp hx'⟩
      rw [hz, Nat.zero_testBit] at hb
      exact absurd hb (by simp)
    refine ⟨fun e => ?_, hd⟩
    rw [e] at hd
    have hc : 0 < (vtx h').1.card := by rw [(vtx h').2.1]; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hc
    exact Finset.disjoint_left.mp hd hy hy

/-- Every vertex has an index in `sgMasks n k`. -/
theorem exists_index {n k : ℕ} (w : SGVert n k) :
    ∃ (j : ℕ) (mj : ℕ) (hj : (sgMasks n k)[j]? = some mj), vtx (List.mem_of_getElem? hj) = w := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (mem_sgMasks w)
  exact ⟨j, _, hj, (vtx_congr _ _ rfl).trans (vtx_maskOf w)⟩

/-- Indices of a duplicate-free list are equal iff the decoded vertices are. -/
theorem index_eq_iff {n k : ℕ} (hnd : (sgMasks n k).Nodup) {i l mi ml : ℕ}
    (hi : (sgMasks n k)[i]? = some mi) (hl : (sgMasks n k)[l]? = some ml) :
    i = l ↔ vtx (List.mem_of_getElem? hi) = vtx (List.mem_of_getElem? hl) := by
  constructor
  · rintro rfl
    rw [hi] at hl
    exact vtx_congr _ _ (Option.some.inj hl)
  · intro e
    have hm := vtx_inj _ _ e
    subst hm
    have hlt : i < (sgMasks n k).length := (List.getElem?_eq_some_iff.mp hi).1
    exact (hnd.getElem?_inj hlt).mp (hi.trans hl.symm)

/-- A walk of length at most `t + 1` is empty or starts with an edge. -/
theorem walk_le_succ_iff {V : Type*} {G : SimpleGraph V} {u v : V} {t : ℕ} :
    (∃ p : G.Walk u v, p.length ≤ t + 1) ↔ u = v ∨ ∃ w, G.Adj u w ∧ ∃ q : G.Walk w v, q.length ≤ t := by
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | nil => exact Or.inl rfl
    | cons h q =>
      refine Or.inr ⟨_, h, q, ?_⟩
      simp only [SimpleGraph.Walk.length_cons] at hp
      omega
  · rintro (rfl | ⟨w, h, q, hq⟩)
    · exact ⟨SimpleGraph.Walk.nil, by simp⟩
    · exact ⟨SimpleGraph.Walk.cons h q, by simp only [SimpleGraph.Walk.length_cons]; omega⟩

/-- A walk of length at most `t + 1` has length at most `t` or ends with an edge. -/
theorem walk_le_succ_iff' {V : Type*} {G : SimpleGraph V} {u v : V} {t : ℕ} :
    (∃ p : G.Walk u v, p.length ≤ t + 1) ↔
      (∃ p : G.Walk u v, p.length ≤ t) ∨ ∃ w, (∃ q : G.Walk u w, q.length ≤ t) ∧ G.Adj w v := by
  constructor
  · rintro ⟨p, hp⟩
    have hr : ∃ p' : G.Walk v u, p'.length ≤ t + 1 :=
      ⟨p.reverse, by rw [SimpleGraph.Walk.length_reverse]; exact hp⟩
    rcases walk_le_succ_iff.mp hr with rfl | ⟨w, hw, q, hq⟩
    · exact Or.inl ⟨SimpleGraph.Walk.nil, by simp⟩
    · exact Or.inr ⟨w, ⟨q.reverse, by rw [SimpleGraph.Walk.length_reverse]; exact hq⟩, hw.symm⟩
  · rintro (⟨p, hp⟩ | ⟨w, ⟨q, hq⟩, h⟩)
    · exact ⟨p, by omega⟩
    · exact ⟨q.concat h, by rw [SimpleGraph.Walk.length_concat]; omega⟩

theorem walk_le_zero_iff {V : Type*} {G : SimpleGraph V} {u v : V} :
    (∃ p : G.Walk u v, p.length ≤ 0) ↔ u = v := by
  constructor
  · rintro ⟨p, hp⟩
    exact SimpleGraph.Walk.eq_of_length_eq_zero (p := p) (by omega)
  · rintro rfl
    exact ⟨SimpleGraph.Walk.nil, le_refl _⟩

/-- The breadth-first search from index `s` finds exactly the balls around the `s`-th vertex (for `k ≥ 1` and a
duplicate-free list). -/
theorem reach_spec {n k : ℕ} (hk : 1 ≤ k) (hnd : (sgMasks n k).Nodup) {s ms : ℕ}
    (hs : (sgMasks n k)[s]? = some ms) :
    ∀ (t l ml : ℕ) (hl : (sgMasks n k)[l]? = some ml),
      (reach (adjLists (sgMasks n k)) s t).testBit l = true ↔
        ∃ p : (SG n k).Walk (vtx (List.mem_of_getElem? hs)) (vtx (List.mem_of_getElem? hl)), p.length ≤ t := by
  intro t
  induction t with
  | zero =>
    intro l ml hl
    rw [reach, Nat.testBit_two_pow, decide_eq_true_eq, walk_le_zero_iff]
    exact index_eq_iff hnd hs hl
  | succ t ih =>
    intro l ml hl
    rw [reach, testBit_lor, Bool.or_eq_true, ih l ml hl, walk_le_succ_iff', testBit_orSel]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨j, x, hx, hR, hxl⟩
      obtain ⟨mj, hj, rfl⟩ := adjLists_getElem? hx
      exact ⟨vtx (List.mem_of_getElem? hj), (ih j mj hj).mp hR,
        (adj_vtx_iff hk _ _).mpr ((testBit_adjRow hl).mp hxl)⟩
    · rintro ⟨w, hw, hadj⟩
      obtain ⟨j, mj, hj, rfl⟩ := exists_index w
      exact ⟨j, _, adjLists_getElem hj, (ih j mj hj).mpr hw,
        (testBit_adjRow hl).mpr ((adj_vtx_iff hk _ _).mp hadj)⟩

/-- Distances in `SG(n,k)` read off the breadth-first search. -/
theorem edist_le_iff {n k : ℕ} (hk : 1 ≤ k) (hnd : (sgMasks n k).Nodup) {t s l ms ml : ℕ}
    (hs : (sgMasks n k)[s]? = some ms) (hl : (sgMasks n k)[l]? = some ml) :
    (SG n k).edist (vtx (List.mem_of_getElem? hs)) (vtx (List.mem_of_getElem? hl)) ≤ t ↔
      (reach (adjLists (sgMasks n k)) s t).testBit l = true := by
  rw [reach_spec hk hnd hs t l ml hl]
  constructor
  · intro h
    have hr : (SG n k).Reachable (vtx (List.mem_of_getElem? hs)) (vtx (List.mem_of_getElem? hl)) :=
      SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top t) h)
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
    refine ⟨p, ?_⟩
    rw [← hp] at h
    exact_mod_cast h
  · rintro ⟨p, hp⟩
    exact (SimpleGraph.edist_le p).trans (by exact_mod_cast hp)

/-- A pair at distance exactly `t + 1`: index `l` is reached from `s` at step `t + 1` but not at step `t`. -/
def pairCheck (A : List ℕ) (s t l : ℕ) : Bool :=
  (reach A s (t + 1)).testBit l && !(reach A s t).testBit l

theorem edist_eq_of_pairCheck {n k t s l ms ml : ℕ} (hk : 1 ≤ k) (hnd : (sgMasks n k).Nodup)
    (hs : (sgMasks n k)[s]? = some ms) (hl : (sgMasks n k)[l]? = some ml)
    (h : pairCheck (adjLists (sgMasks n k)) s t l = true) :
    (SG n k).edist (vtx (List.mem_of_getElem? hs)) (vtx (List.mem_of_getElem? hl)) = (t + 1 : ℕ) := by
  unfold pairCheck at h
  rw [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2⟩ := h
  have hle := (edist_le_iff (t := t + 1) hk hnd hs hl).mpr h1
  have hnle : ¬ (SG n k).edist (vtx (List.mem_of_getElem? hs)) (vtx (List.mem_of_getElem? hl)) ≤ t := by
    rw [edist_le_iff hk hnd hs hl, h2]
    simp
  have hne : (SG n k).edist (vtx (List.mem_of_getElem? hs)) (vtx (List.mem_of_getElem? hl)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hd] at hle hnle ⊢
  have h1 : d ≤ t + 1 := by exact_mod_cast hle
  have h2 : ¬ d ≤ t := fun h => hnle (by exact_mod_cast h)
  have : d = t + 1 := by omega
  rw [this]

end SGDiam
