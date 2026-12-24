import SGDiam.Mono.Near
import SGDiam.SpecUpper
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The upper bound for all `r ≥ 2` (Lemma 4.2 and Theorem 4.3 of the note)

Let `N = 2k + r` and `m = ⌊r/2⌋`, and divide the positions `0, …, N - 1` into two classes, the even and the odd ones.
Let `u` be a vertex of `SG(N,k)`, let `B` be the set of its elements in one class, and let `b = |B|`. If `Nb` is the set
of positions with a neighbour in `B` and `Bo` the set of those with both neighbours in `B`, then `|Nb| + |Bo| = 2b`
(`cnt_nb_add`). No position of `Nb` lies in `u`; so, for even `N`, `Nb` and the set of the elements of `u` in the other
class are disjoint subsets of that class, which has `k + m` elements. Hence `|Nb| ≤ b + m` and `|Bo| ≥ b - m`. The set
`Bo` together with the positions of the first class outside `u` is independent, avoids `u` and has at least `k`
elements. So it contains a neighbour `w` of `u` with at most `max {0, b - m}` elements in the second class (`step`,
Lemma 4.2).

For odd `N` the positions `0` and `N - 1` are adjacent and both even, and `step` distinguishes a few cases there.

Let `T = ⌈k/m⌉ - 1`, and let `u, v` be two vertices. The two first classes of a walk from `u` and of a walk from `v` can
be chosen such that `u` and `v` have at most `k` elements in them in total, and such that the walks arrive at the same
class after `s` and `t` steps, for all `s + t = T`. For a suitable `s` the last vertices `u', v'` have at most `m`
elements in total in that class (`steps`, `edist_le_of_class`). So `k` elements of the class lie outside `u'` and `v'`
and form a common neighbour (`edist_le_two_of_few`), and `d(u,v) ≤ T + 2`.
-/

namespace SGDiam.Mono

open SGCrit

variable {N : ℕ}

theorem succ_cases (i : Fin N) :
    (i.val + 1 < N ∧ (cycSucc i).val = i.val + 1) ∨ (i.val + 1 = N ∧ (cycSucc i).val = 0) := by
  have h := i.isLt
  by_cases h1 : i.val + 1 < N
  · exact Or.inl ⟨h1, cycSucc_val_of_lt h1⟩
  · have h2 : i.val + 1 = N := by omega
    exact Or.inr ⟨h2, cycSucc_val_of_eq h2⟩

theorem pred_cases (i : Fin N) :
    (0 < i.val ∧ (cycPred i).val = i.val - 1) ∨ (i.val = 0 ∧ (cycPred i).val = N - 1) := by
  rcases Nat.eq_zero_or_pos i.val with h | h
  · exact Or.inr ⟨h, cycPred_val_of_zero h⟩
  · exact Or.inl ⟨h, cycPred_val_of_pos h⟩

/-! ### Counting -/

/-- The number of positions `i < 2q` with `i ≡ c (mod 2)`. -/
theorem cnt_class {c q : ℕ} (hc : c < 2) (hq : 2 * q + c ≤ N + 1) :
    cnt (fun i : Fin N => i.val % 2 = c ∧ i.val < 2 * q) = q := by
  rw [← card_toS]
  refine Eq.trans ?_ (Finset.card_range q)
  apply Finset.card_bij (fun i _ => i.val / 2)
  · intro i hi
    have h : i.val % 2 = c ∧ i.val < 2 * q := mem_toS.mp hi
    rw [Finset.mem_range]
    omega
  · intro i hi j hj hij
    have h1 : i.val % 2 = c ∧ i.val < 2 * q := mem_toS.mp hi
    have h2 : j.val % 2 = c ∧ j.val < 2 * q := mem_toS.mp hj
    have h3 : i.val / 2 = j.val / 2 := hij
    exact Fin.ext (by omega)
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨⟨2 * j + c, by omega⟩, mem_toS.mpr ?_, ?_⟩
    · show (2 * j + c) % 2 = c ∧ 2 * j + c < 2 * q
      omega
    · show (2 * j + c) / 2 = j
      omega

/-- The number of even positions. -/
theorem cnt_even (N : ℕ) : cnt (fun i : Fin N => i.val % 2 = 0) = (N + 1) / 2 := by
  rw [← cnt_class (N := N) (c := 0) (q := (N + 1) / 2) (by omega) (by omega)]
  refine cnt_congr fun i => ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
  have := i.isLt
  omega

/-- The number of odd positions. -/
theorem cnt_odd (N : ℕ) : cnt (fun i : Fin N => i.val % 2 = 1) = N / 2 := by
  rw [← cnt_class (N := N) (c := 1) (q := N / 2) (by omega) (by omega)]
  refine cnt_congr fun i => ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
  have := i.isLt
  omega

theorem cnt_single (z : Fin N) : cnt (fun i => i = z) = 1 := by
  rw [← Finset.card_singleton z, ← cnt_mem]
  exact cnt_congr fun i => by rw [Finset.mem_singleton]

/-- The elements of `u` in the class of the positions `≡ c (mod 2)`. -/
def In (u : Finset (Fin N)) (c : ℕ) (i : Fin N) : Prop := i ∈ u ∧ i.val % 2 = c

/-- The positions with a neighbour in `In u c`. -/
def Nb (u : Finset (Fin N)) (c : ℕ) (i : Fin N) : Prop := In u c (cycSucc i) ∨ In u c (cycPred i)

/-- The positions with both neighbours in `In u c`. -/
def Bo (u : Finset (Fin N)) (c : ℕ) (i : Fin N) : Prop := In u c (cycSucc i) ∧ In u c (cycPred i)

theorem cnt_nb_add (u : Finset (Fin N)) (c : ℕ) : cnt (Nb u c) + cnt (Bo u c) = 2 * cnt (In u c) := by
  have h1 := cnt_or (P := fun i => In u c (cycSucc i)) (Q := Bo u c)
    (R := fun i => In u c (cycSucc i) ∧ ¬ In u c (cycPred i))
    (fun i => by unfold Bo; tauto) (fun i e1 e2 => e2.2 e1.2)
  have h2 := cnt_or (P := Nb u c) (Q := fun i => In u c (cycPred i))
    (R := fun i => In u c (cycSucc i) ∧ ¬ In u c (cycPred i))
    (fun i => by unfold Nb; tauto) (fun i e1 e2 => e2.2 e1)
  have h3 := cnt_shift (In u c)
  have h4 := cnt_pred (In u c)
  omega

theorem cnt_in_add (u : Finset (Fin N)) : cnt (In u 0) + cnt (In u 1) = u.card := by
  rw [← cnt_mem, ← cnt_or (P := fun i => i ∈ u) (Q := In u 0) (R := In u 1)]
  · intro i
    constructor
    · intro h
      rcases Nat.mod_two_eq_zero_or_one i.val with h1 | h1
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h1⟩
    · rintro (h | h)
      · exact h.1
      · exact h.1
  · intro i h1 h2
    have e1 := h1.2
    have e2 := h2.2
    omega

theorem nb_notMem {u : Finset (Fin N)} (hu : CycIndep u) {c : ℕ} {i : Fin N} (h : Nb u c i) : i ∉ u := by
  intro hi
  rcases h with h | h
  · exact hu i hi h.1
  · have h1 := hu _ h.1
    rw [cycSucc_cycPred] at h1
    exact h1 hi

/-! ### Independent sets that avoid a vertex -/

/-- The set `X ∪ Bo` is independent if `X` is independent and avoids `u`. -/
theorem bo_indep {u : Finset (Fin N)} (hu : CycIndep u) {c : ℕ} {X : Fin N → Prop} (hX : ∀ i, X i → i ∉ u)
    (hXX : ∀ i, X i → ¬ X (cycSucc i)) :
    ∀ i, X i ∨ Bo u c i → ¬ (X (cycSucc i) ∨ Bo u c (cycSucc i)) := by
  rintro i (h | h) (h' | h')
  · exact hXX i h h'
  · have h1 := h'.2
    rw [cycPred_cycSucc] at h1
    exact hX i h h1.1
  · exact hX _ h' h.1.1
  · have h1 := h'.2
    rw [cycPred_cycSucc] at h1
    exact hu i h1.1 h.1.1

/-- One more position `z` can be added to an independent set that contains no neighbour of `z`. -/
theorem add_indep {V : Fin N → Prop} (hV : ∀ i, V i → ¬ V (cycSucc i)) {z : Fin N} (h1 : ¬ V (cycSucc z))
    (h2 : ¬ V (cycPred z)) (h3 : cycSucc z ≠ z) :
    ∀ i, V i ∨ i = z → ¬ (V (cycSucc i) ∨ cycSucc i = z) := by
  rintro i (h | h) (h' | h')
  · exact hV i h h'
  · rw [← h', cycPred_cycSucc] at h2
    exact h2 h
  · rw [h] at h'
    exact h1 h'
  · rw [h] at h'
    exact h3 h'

/-- An independent set `V` with at least `k` elements that avoids `u` contains a neighbour of `u` with at most
`max {0, k - |X|}` elements outside a given subset `X` of `V`. -/
theorem exists_nbr {k : ℕ} (hk : 1 ≤ k) (u : SGVert N k) {V X : Fin N → Prop} (hXV : ∀ i, X i → V i)
    (hV : ∀ i, V i → ¬ V (cycSucc i)) (hu : ∀ i, V i → i ∉ u.1) (hc : k ≤ cnt V) :
    ∃ w : SGVert N k, (SG N k).Adj u w ∧ cnt (fun i => i ∈ w.1 ∧ ¬ X i) ≤ k - cnt X := by
  classical
  rcases le_total (cnt X) k with h | h
  · obtain ⟨W, h1, h2, h3⟩ := Finset.exists_subsuperset_card_eq (s := toS X) (t := toS V)
      (fun i hi => mem_toS.mpr (hXV i (mem_toS.mp hi))) (n := k) h hc
    have hW : ∀ i, i ∈ W → V i := fun i hi => mem_toS.mp (h2 hi)
    refine ⟨⟨W, h3, fun i a b => hV i (hW i a) (hW _ b)⟩, adj_of_disj hk (fun i a b => hu i (hW i b) a), ?_⟩
    have e := cnt_or (P := fun i => i ∈ W) (Q := X) (R := fun i => i ∈ W ∧ ¬ X i)
      (fun i => ⟨fun a => (em (X i)).elim Or.inl (fun b => Or.inr ⟨a, b⟩),
        fun a => a.elim (fun b => h1 (mem_toS.mpr b)) (fun b => b.1)⟩) (fun i a b => b.2 a)
    rw [cnt_mem, h3] at e
    show cnt (fun i => i ∈ W ∧ ¬ X i) ≤ k - cnt X
    omega
  · obtain ⟨W, h1, h2⟩ := Finset.exists_subset_card_eq (s := toS X) (n := k) h
    have hW : ∀ i, i ∈ W → X i := fun i hi => mem_toS.mp (h1 hi)
    refine ⟨⟨W, h2, fun i a b => hV i (hXV i (hW i a)) (hXV _ (hW _ b))⟩,
      adj_of_disj hk (fun i a b => hu i (hXV i (hW i b)) a), ?_⟩
    have e := cnt_or (P := fun i => i ∈ W) (Q := fun i => i ∈ W) (R := fun i => i ∈ W ∧ ¬ X i)
      (fun i => ⟨Or.inl, fun a => a.elim id (fun b => b.1)⟩) (fun i a b => b.2 (hW i a))
    show cnt (fun i => i ∈ W ∧ ¬ X i) ≤ k - cnt X
    omega

/-! ### One step -/

/-- **One step** (Lemma 4.2 of the note). Let `c` be `0` or `1`. Every vertex `u` of `SG(2k+r,k)` has a neighbour `w`
with at most `max {0, b - ⌊r/2⌋}` elements in the class of the positions `≡ 1 - c (mod 2)`, where `b` is the number of
elements of `u` in the class of the positions `≡ c (mod 2)`. -/
theorem step {k r : ℕ} (hk : 1 ≤ k) (u : SGVert (2 * k + r) k) {c : ℕ} (hc : c < 2) :
    ∃ w : SGVert (2 * k + r) k, (SG (2 * k + r) k).Adj u w ∧
      cnt (In w.1 (1 - c)) ≤ cnt (In u.1 c) - r / 2 := by
  have hind := u.2.2
  -- it suffices to find an independent set `V` that avoids `u` and has many elements in the first class
  suffices h : ∃ V X : Fin (2 * k + r) → Prop, (∀ i, X i → V i) ∧ (∀ i, V i → ¬ V (cycSucc i)) ∧
      (∀ i, V i → i ∉ u.1) ∧ k ≤ cnt V ∧ (∀ i, X i → i.val % 2 = c) ∧ k + r / 2 ≤ cnt X + cnt (In u.1 c) by
    obtain ⟨V, X, h1, h2, h3, h4, h5, h6⟩ := h
    obtain ⟨w, hw, hw'⟩ := exists_nbr hk u h1 h2 h3 h4
    refine ⟨w, hw, le_trans (cnt_mono fun i hi => ⟨hi.1, fun hx => ?_⟩) (hw'.trans (by omega))⟩
    have e1 := h5 i hx
    have e2 := hi.2
    omega
  have b1 := cnt_nb_add u.1 c
  have b2 := cnt_in_add u.1
  rw [u.2.1] at b2
  have b3 : cnt (In u.1 c) + cnt (In u.1 (1 - c)) = k := by
    interval_cases c
    · exact b2
    · rw [Nat.add_comm]
      exact b2
  have ev := cnt_even (2 * k + r)
  have od := cnt_odd (2 * k + r)
  -- `Nb` and the elements of `u` in the other class are disjoint
  have hNA : cnt (fun i => Nb u.1 c i ∨ In u.1 (1 - c) i) = cnt (Nb u.1 c) + cnt (In u.1 (1 - c)) :=
    cnt_or (fun _ => Iff.rfl) (fun i h1 h2 => nb_notMem hind h1 h2.1)
  have hboU : ∀ i, Bo u.1 c i → i ∉ u.1 := fun i h => nb_notMem hind (Or.inl h.1)
  rcases Nat.even_or_odd' r with ⟨m, hm | hm⟩
  · -- `r` even: the neighbours of a position lie in the other class
    have hs : ∀ i : Fin (2 * k + r), (cycSucc i).val % 2 = 1 - i.val % 2 := by
      intro i
      rcases succ_cases i with h | h <;> omega
    have hp : ∀ i : Fin (2 * k + r), (cycPred i).val % 2 = 1 - i.val % 2 := by
      intro i
      have := i.isLt
      rcases pred_cases i with h | h <;> omega
    have hcl : ∀ d, d < 2 → cnt (fun i : Fin (2 * k + r) => i.val % 2 = d) = k + m := by
      intro d hd
      interval_cases d <;> omega
    have hbo : ∀ i, Bo u.1 c i → i.val % 2 ≠ c := by
      intro i h
      have h1 := h.1.2
      have h2 := hs i
      omega
    refine ⟨fun i => (i ∉ u.1 ∧ i.val % 2 = c) ∨ Bo u.1 c i, fun i => i ∉ u.1 ∧ i.val % 2 = c,
      fun i h => Or.inl h, ?_, ?_, ?_, fun i h => h.2, ?_⟩
    · refine bo_indep hind (fun i h => h.1) (fun i h h' => ?_)
      have h1 := hs i
      have h2 := h.2
      have h3 := h'.2
      omega
    · rintro i (h | h)
      · exact h.1
      · exact hboU i h
    all_goals
      have c1 := cnt_or (P := fun i : Fin (2 * k + r) => i.val % 2 = c) (Q := fun i => i ∉ u.1 ∧ i.val % 2 = c)
        (R := In u.1 c) (fun i => by unfold In; tauto) (fun i h1 h2 => h1.1 h2.1)
      rw [hcl c hc] at c1
    · have c2 := cnt_or (P := fun i => (i ∉ u.1 ∧ i.val % 2 = c) ∨ Bo u.1 c i) (Q := fun i => i ∉ u.1 ∧ i.val % 2 = c)
        (R := Bo u.1 c) (fun _ => Iff.rfl) (fun i h1 h2 => hbo i h2 h1.2)
      have c3 : cnt (fun i => Nb u.1 c i ∨ In u.1 (1 - c) i) ≤ cnt (fun i : Fin (2 * k + r) => i.val % 2 = 1 - c) := by
        refine cnt_mono fun i h => ?_
        rcases h with (h | h) | h
        · have h1 := h.2
          have h2 := hs i
          omega
        · have h1 := h.2
          have h2 := hp i
          omega
        · exact h.2
      rw [hcl (1 - c) (by omega)] at c3
      omega
    · omega
  · -- `r` odd: the positions `0` and `2k + r - 1` are adjacent and both even
    obtain ⟨z0, hz0⟩ : ∃ z : Fin (2 * k + r), z.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
    obtain ⟨zl, hzl⟩ : ∃ z : Fin (2 * k + r), z.val + 1 = 2 * k + r := ⟨⟨2 * k + r - 1, by omega⟩, by
      show 2 * k + r - 1 + 1 = 2 * k + r
      omega⟩
    have hsl : cycSucc zl = z0 := Fin.ext (by rcases succ_cases zl with h | h <;> omega)
    have hp0 : cycPred z0 = zl := by rw [← hsl, cycPred_cycSucc]
    have hnot : ¬ (zl ∈ u.1 ∧ z0 ∈ u.1) := by
      rintro ⟨h1, h2⟩
      have := hind zl h1
      rw [hsl] at this
      exact this h2
    -- a position other than these two has its neighbours in the other class
    have hs : ∀ i : Fin (2 * k + r), i = zl ∨ (i ≠ zl ∧ (cycSucc i).val % 2 = 1 - i.val % 2) := by
      intro i
      by_cases h : i = zl
      · exact Or.inl h
      · refine Or.inr ⟨h, ?_⟩
        have h1 : i.val ≠ zl.val := fun e => h (Fin.ext e)
        rcases succ_cases i with h2 | h2 <;> omega
    have hp : ∀ i : Fin (2 * k + r), i = z0 ∨ (i ≠ z0 ∧ (cycPred i).val % 2 = 1 - i.val % 2) := by
      intro i
      by_cases h : i = z0
      · exact Or.inl h
      · refine Or.inr ⟨h, ?_⟩
        have h1 : i.val ≠ z0.val := fun e => h (Fin.ext e)
        rcases pred_cases i with h2 | h2 <;> omega
    interval_cases c
    · -- the first class consists of the even positions
      have hbo : ∀ i, Bo u.1 0 i → i.val % 2 ≠ 0 := by
        intro i h h0
        have h1 := h.1.2
        have h2 := h.2.2
        rcases hs i with h3 | ⟨-, h3⟩
        · rcases hp i with h4 | ⟨-, h4⟩
          · have h5 : zl.val = z0.val := by rw [← h3, h4]
            omega
          · omega
        · omega
      by_cases hd : z0 ∈ u.1 ∨ zl ∈ u.1
      · -- one of `0`, `N - 1` lies in `u`
        obtain ⟨e, he⟩ : ∃ e : Fin (2 * k + r), (zl ∈ u.1 → e = z0) ∧ (z0 ∈ u.1 → e = zl) := by
          rcases hd with h | h
          · exact ⟨zl, fun h' => absurd ⟨h', h⟩ hnot, fun _ => rfl⟩
          · exact ⟨z0, fun _ => rfl, fun h' => absurd ⟨h, h'⟩ hnot⟩
        have c1 := cnt_or (P := fun i : Fin (2 * k + r) => i.val % 2 = 0) (Q := fun i => i ∉ u.1 ∧ i.val % 2 = 0)
          (R := In u.1 0) (fun i => by unfold In; tauto) (fun i h1 h2 => h1.1 h2.1)
        refine ⟨fun i => (i ∉ u.1 ∧ i.val % 2 = 0) ∨ Bo u.1 0 i, fun i => i ∉ u.1 ∧ i.val % 2 = 0,
          fun i h => Or.inl h, ?_, ?_, ?_, fun i h => h.2, by omega⟩
        · refine bo_indep hind (fun i h => h.1) (fun i h h' => ?_)
          rcases hs i with h1 | ⟨-, h1⟩
          · subst h1
            rw [hsl] at h'
            exact hd.elim h'.1 h.1
          · have h2 := h.2
            have h3 := h'.2
            omega
        · rintro i (h | h)
          · exact h.1
          · exact hboU i h
        · have c2 := cnt_or (P := fun i => (i ∉ u.1 ∧ i.val % 2 = 0) ∨ Bo u.1 0 i)
            (Q := fun i => i ∉ u.1 ∧ i.val % 2 = 0) (R := Bo u.1 0) (fun _ => Iff.rfl) (fun i h1 h2 => hbo i h2 h1.2)
          have c3 : cnt (fun i => Nb u.1 0 i ∨ In u.1 (1 - 0) i) ≤
              cnt (fun i : Fin (2 * k + r) => i.val % 2 = 1) + cnt (fun i => i = e) := by
            refine cnt_le_or fun i h => ?_
            rcases h with (h | h) | h
            · have h1 := h.2
              rcases hs i with h2 | ⟨-, h2⟩
              · subst h2
                have h3 := h.1
                rw [hsl] at h3
                exact Or.inr (he.2 h3).symm
              · exact Or.inl (by omega)
            · have h1 := h.2
              rcases hp i with h2 | ⟨-, h2⟩
              · subst h2
                have h3 := h.1
                rw [hp0] at h3
                exact Or.inr (he.1 h3).symm
              · exact Or.inl (by omega)
            · exact Or.inl h.2
          rw [cnt_single] at c3
          have h1 : 1 - 0 = 1 := rfl
          rw [h1] at hNA c3
          omega
      · -- neither of `0`, `N - 1` lies in `u`: leave out `N - 1`
        rw [not_or] at hd
        have c0 := cnt_or (P := fun i : Fin (2 * k + r) => i.val % 2 = 0)
          (Q := fun i => (i ∉ u.1 ∧ i.val % 2 = 0 ∧ i ≠ zl) ∨ In u.1 0 i) (R := fun i => i = zl)
          (fun i => by
            constructor
            · intro h
              by_cases h1 : i ∈ u.1
              · exact Or.inl (Or.inr ⟨h1, h⟩)
              · by_cases h2 : i = zl
                · exact Or.inr h2
                · exact Or.inl (Or.inl ⟨h1, h, h2⟩)
            · rintro ((h | h) | h)
              · exact h.2.1
              · exact h.2
              · rw [h]
                omega)
          (fun i h h' => by
            rcases h with h | h
            · exact h.2.2 h'
            · exact hd.2 (h' ▸ h.1))
        have c1 := cnt_or (P := fun i : Fin (2 * k + r) => (i ∉ u.1 ∧ i.val % 2 = 0 ∧ i ≠ zl) ∨ In u.1 0 i)
          (Q := fun i => i ∉ u.1 ∧ i.val % 2 = 0 ∧ i ≠ zl) (R := In u.1 0) (fun _ => Iff.rfl)
          (fun i h1 h2 => h1.1 h2.1)
        rw [cnt_single] at c0
        refine ⟨fun i => (i ∉ u.1 ∧ i.val % 2 = 0 ∧ i ≠ zl) ∨ Bo u.1 0 i, fun i => i ∉ u.1 ∧ i.val % 2 = 0 ∧ i ≠ zl,
          fun i h => Or.inl h, ?_, ?_, ?_, fun i h => h.2.1, by omega⟩
        · refine bo_indep hind (fun i h => h.1) (fun i h h' => ?_)
          rcases hs i with h1 | ⟨-, h1⟩
          · exact h.2.2 h1
          · have h2 := h.2.1
            have h3 := h'.2.1
            omega
        · rintro i (h | h)
          · exact h.1
          · exact hboU i h
        · have c2 := cnt_or (P := fun i => (i ∉ u.1 ∧ i.val % 2 = 0 ∧ i ≠ zl) ∨ Bo u.1 0 i)
            (Q := fun i => i ∉ u.1 ∧ i.val % 2 = 0 ∧ i ≠ zl) (R := Bo u.1 0) (fun _ => Iff.rfl)
            (fun i h1 h2 => hbo i h2 h1.2.1)
          have c3 : cnt (fun i => Nb u.1 0 i ∨ In u.1 (1 - 0) i) ≤
              cnt (fun i : Fin (2 * k + r) => i.val % 2 = 1) := by
            refine cnt_mono fun i h => ?_
            rcases h with (h | h) | h
            · have h1 := h.2
              rcases hs i with h2 | ⟨-, h2⟩
              · subst h2
                have h3 := h.1
                rw [hsl] at h3
                exact absurd h3 hd.1
              · omega
            · have h1 := h.2
              rcases hp i with h2 | ⟨-, h2⟩
              · subst h2
                have h3 := h.1
                rw [hp0] at h3
                exact absurd h3 hd.2
              · omega
            · exact h.2
          have h1 : 1 - 0 = 1 := rfl
          rw [h1] at hNA c3
          omega
    · -- the first class consists of the odd positions
      have hnb : ∀ i, Nb u.1 1 i → i.val % 2 = 0 := by
        intro i h
        rcases h with h | h
        · have h1 := h.2
          rcases hs i with h2 | ⟨-, h2⟩
          · rw [h2]
            omega
          · omega
        · have h1 := h.2
          rcases hp i with h2 | ⟨-, h2⟩
          · rw [h2]
            omega
          · omega
      have hbo : ∀ i, Bo u.1 1 i → i.val % 2 = 0 := fun i h => hnb i (Or.inl h.1)
      have c1 := cnt_or (P := fun i : Fin (2 * k + r) => i.val % 2 = 1) (Q := fun i => i ∉ u.1 ∧ i.val % 2 = 1)
        (R := In u.1 1) (fun i => by unfold In; tauto) (fun i h1 h2 => h1.1 h2.1)
      have c2 := cnt_or (P := fun i => (i ∉ u.1 ∧ i.val % 2 = 1) ∨ Bo u.1 1 i) (Q := fun i => i ∉ u.1 ∧ i.val % 2 = 1)
        (R := Bo u.1 1) (fun _ => Iff.rfl) (fun i h1 h2 => by
          have h3 := hbo i h2
          have h4 := h1.2
          omega)
      have hV0 : ∀ i, (i ∉ u.1 ∧ i.val % 2 = 1) ∨ Bo u.1 1 i →
          ¬ ((cycSucc i ∉ u.1 ∧ (cycSucc i).val % 2 = 1) ∨ Bo u.1 1 (cycSucc i)) := by
        refine bo_indep (X := fun i => i ∉ u.1 ∧ i.val % 2 = 1) hind (fun i h => h.1) (fun i h h' => ?_)
        have h2 := h.2
        have h3 := h'.2
        rcases hs i with h1 | ⟨-, h1⟩
        · rw [h1] at h2
          omega
        · omega
      have hU0 : ∀ i, (i ∉ u.1 ∧ i.val % 2 = 1) ∨ Bo u.1 1 i → i ∉ u.1 := by
        rintro i (h | h)
        · exact h.1
        · exact hboU i h
      have h1 : 1 - 1 = 0 := rfl
      rw [h1] at hNA
      by_cases hz : ∃ z, (z = z0 ∨ z = zl) ∧ Nb u.1 1 z
      · -- one of `0`, `N - 1` has a neighbour in the first class that lies in `u`: add it
        obtain ⟨z, hz1, hz2⟩ := hz
        have hzev := hnb z hz2
        have hznot : ¬ ((z ∉ u.1 ∧ z.val % 2 = 1) ∨ Bo u.1 1 z) := by
          rintro (h | h)
          · have := h.2
            omega
          · have e1 := h.1.2
            have e2 := h.2.2
            rcases hz1 with h3 | h3
            · rw [h3, hp0] at e2
              omega
            · rw [h3, hsl] at e1
              omega
        have c3 := cnt_or (P := fun i => ((i ∉ u.1 ∧ i.val % 2 = 1) ∨ Bo u.1 1 i) ∨ i = z)
          (Q := fun i => (i ∉ u.1 ∧ i.val % 2 = 1) ∨ Bo u.1 1 i) (R := fun i => i = z) (fun _ => Iff.rfl)
          (fun i h h' => hznot (h' ▸ h))
        have c4 : cnt (fun i => Nb u.1 1 i ∨ In u.1 0 i) ≤ cnt (fun i : Fin (2 * k + r) => i.val % 2 = 0) := by
          refine cnt_mono fun i h => ?_
          rcases h with h | h
          · exact hnb i h
          · exact h.2
        rw [cnt_single] at c3
        refine ⟨fun i => ((i ∉ u.1 ∧ i.val % 2 = 1) ∨ Bo u.1 1 i) ∨ i = z, fun i => i ∉ u.1 ∧ i.val % 2 = 1,
          fun i h => Or.inl (Or.inl h), ?_, ?_, by omega, fun i h => h.2, by omega⟩
        · refine add_indep (V := fun i => (i ∉ u.1 ∧ i.val % 2 = 1) ∨ Bo u.1 1 i) hV0 ?_ ?_ ?_
          · rintro (h | h)
            · rcases hz1 with h3 | h3
              · subst h3
                rcases hz2 with h4 | h4
                · exact h.1 h4.1
                · have h5 := h4.2
                  rw [hp0] at h5
                  omega
              · have h5 := h.2
                rw [h3, hsl] at h5
                omega
            · have h5 := h.2.2
              rw [cycPred_cycSucc] at h5
              omega
          · rintro (h | h)
            · rcases hz1 with h3 | h3
              · have h5 := h.2
                rw [h3, hp0] at h5
                omega
              · subst h3
                rcases hz2 with h4 | h4
                · have h5 := h4.2
                  rw [hsl] at h5
                  omega
                · exact h.1 h4.1
            · have h5 := h.1.2
              rw [cycSucc_cycPred] at h5
              omega
          · intro h
            have h5 : (cycSucc z).val = z.val := by rw [h]
            rcases succ_cases z with h6 | h6 <;> omega
        · rintro i (h | h)
          · exact hU0 i h
          · rw [h]
            exact nb_notMem hind hz2
      · -- otherwise one of `0`, `N - 1` lies neither in `Nb` nor in `u`
        obtain ⟨e, he1, he2⟩ : ∃ e, (e = z0 ∨ e = zl) ∧ e ∉ u.1 := by
          by_cases h : zl ∈ u.1
          · exact ⟨z0, Or.inl rfl, fun h' => hnot ⟨h, h'⟩⟩
          · exact ⟨zl, Or.inr rfl, h⟩
        have c3 := cnt_or (P := fun i => (Nb u.1 1 i ∨ In u.1 0 i) ∨ i = e) (Q := fun i => Nb u.1 1 i ∨ In u.1 0 i)
          (R := fun i => i = e) (fun _ => Iff.rfl) (fun i h h' => by
            subst h'
            rcases h with h | h
            · exact hz ⟨i, he1, h⟩
            · exact he2 h.1)
        have c4 : cnt (fun i => (Nb u.1 1 i ∨ In u.1 0 i) ∨ i = e) ≤
            cnt (fun i : Fin (2 * k + r) => i.val % 2 = 0) := by
          refine cnt_mono fun i h => ?_
          rcases h with (h | h) | h
          · exact hnb i h
          · exact h.2
          · rw [h]
            rcases he1 with h2 | h2 <;> rw [h2] <;> omega
        rw [cnt_single] at c3
        exact ⟨fun i => (i ∉ u.1 ∧ i.val % 2 = 1) ∨ Bo u.1 1 i, fun i => i ∉ u.1 ∧ i.val % 2 = 1,
          fun i h => Or.inl h, hV0, hU0, by omega, fun i h => h.2, by omega⟩

/-! ### The walks from two vertices -/

/-- `s` steps from `u`, beginning with the class `c` and then with the two classes in turn: they lower the number of
elements in the current class by at least `s⌊r/2⌋`, or to `0`. -/
theorem steps {k r : ℕ} (hk : 1 ≤ k) (s : ℕ) : ∀ (u : SGVert (2 * k + r) k) (c : ℕ), c < 2 →
    ∃ w : SGVert (2 * k + r) k, (SG (2 * k + r) k).edist u w ≤ (s : ℕ∞) ∧
      cnt (In w.1 ((c + s) % 2)) ≤ cnt (In u.1 c) - s * (r / 2) := by
  induction s with
  | zero =>
    intro u c hc
    refine ⟨u, ?_, ?_⟩
    · rw [SimpleGraph.edist_self]
      exact zero_le
    · rw [Nat.add_zero, Nat.mod_eq_of_lt hc, Nat.zero_mul, Nat.sub_zero]
  | succ s ih =>
    intro u c hc
    obtain ⟨w1, hw1, hw1'⟩ := step hk u hc
    obtain ⟨w, hw, hw'⟩ := ih w1 (1 - c) (by omega)
    have e : (1 - c + s) % 2 = (c + (s + 1)) % 2 := by omega
    rw [e] at hw'
    refine ⟨w, (SimpleGraph.edist_triangle (v := w1)).trans ?_, ?_⟩
    · rw [Nat.cast_add, Nat.cast_one, add_comm (s : ℕ∞) 1]
      exact add_le_add (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl hw1)) hw
    · have hs : (s + 1) * (r / 2) = s * (r / 2) + r / 2 := Nat.succ_mul s (r / 2)
      omega

/-- Two vertices with at most `⌊r/2⌋` elements in total in one class are at distance at most `2`: that class contains a
common neighbour. -/
theorem edist_le_two_of_few {k r : ℕ} (hk : 1 ≤ k) {u v : SGVert (2 * k + r) k} {c : ℕ} (hc : c < 2)
    (h : cnt (In u.1 c) + cnt (In v.1 c) ≤ r / 2) : (SG (2 * k + r) k).edist u v ≤ 2 := by
  -- the class `c`, without the position `N - 1` if `N` is odd and `c = 0`
  have h1 := cnt_class (N := 2 * k + r) (c := c) (q := k + r / 2) hc (by omega)
  have h2 : cnt (fun i : Fin (2 * k + r) => i.val % 2 = c ∧ i.val < 2 * (k + r / 2)) ≤
      cnt (fun i => (i.val % 2 = c ∧ i.val < 2 * (k + r / 2)) ∧ i ∉ u.1 ∧ i ∉ v.1) +
        cnt (fun i => In u.1 c i ∨ In v.1 c i) := by
    refine cnt_le_or fun i hi => ?_
    by_cases a1 : i ∈ u.1
    · exact Or.inr (Or.inl ⟨a1, hi.1⟩)
    · by_cases a2 : i ∈ v.1
      · exact Or.inr (Or.inr ⟨a2, hi.1⟩)
      · exact Or.inl ⟨hi, a1, a2⟩
  have h3 : cnt (fun i => In u.1 c i ∨ In v.1 c i) ≤ cnt (In u.1 c) + cnt (In v.1 c) := cnt_le_or fun _ hi => hi
  obtain ⟨w, hw⟩ := exists_vertex (N := 2 * k + r) (k := k)
    (P := fun i => (i.val % 2 = c ∧ i.val < 2 * (k + r / 2)) ∧ i ∉ u.1 ∧ i ∉ v.1) (fun i hi hi' => by
      have e1 := hi.1
      have e2 := hi'.1
      rcases succ_cases i with e3 | e3 <;> omega) (by omega)
  exact edist_le_two (adj_of_disj hk fun i a b => (hw i b).2.1 a) (adj_of_disj hk fun i a b => (hw i a).2.2 b)

/-- `d(u,v) ≤ T + 2`, if `k ≤ (T + 1)⌊r/2⌋` and if the elements of `u` in the class `c` and those of `v` in the class
`c + T` number at most `k` in total. -/
theorem edist_le_of_class {k r T : ℕ} (hk : 1 ≤ k) (hr : 2 ≤ r) (hT : k ≤ (T + 1) * (r / 2))
    {u v : SGVert (2 * k + r) k} {c : ℕ} (hc : c < 2)
    (huv : cnt (In u.1 c) + cnt (In v.1 ((c + T) % 2)) ≤ k) :
    (SG (2 * k + r) k).edist u v ≤ ((T + 1 + 1 : ℕ) : ℕ∞) := by
  obtain ⟨m, hm⟩ : ∃ m, m = r / 2 := ⟨_, rfl⟩
  rw [← hm] at hT
  have hm1 : 1 ≤ m := by omega
  obtain ⟨d, hd⟩ : ∃ d, d = (c + T) % 2 := ⟨_, rfl⟩
  rw [← hd] at huv
  obtain ⟨x, hx⟩ : ∃ x, x = cnt (In u.1 c) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = cnt (In v.1 d) := ⟨_, rfl⟩
  rw [← hx, ← hy] at huv
  -- the numbers of steps
  obtain ⟨s, t, hst, hs1, hs2⟩ : ∃ s t, s + t = T ∧ s * m ≤ x ∧ x ≤ s * m + m := by
    have h1 : x / m * m ≤ x := Nat.div_mul_le_self x m
    rcases le_total (x / m) T with h | h
    · refine ⟨x / m, T - x / m, by omega, h1, ?_⟩
      have h2 := Nat.div_add_mod x m
      have h3 := Nat.mod_lt x (show 0 < m by omega)
      rw [Nat.mul_comm] at h2
      omega
    · refine ⟨T, 0, by omega, (Nat.mul_le_mul_right m h).trans h1, ?_⟩
      have h2 : (T + 1) * m = T * m + m := Nat.succ_mul T m
      omega
  have hsum : (T + 1) * m = s * m + t * m + m := by
    rw [← hst]
    ring
  obtain ⟨u', hu1, hu2⟩ := steps hk s u c hc
  obtain ⟨v', hv1, hv2⟩ := steps hk t v d (by omega)
  have e : (d + t) % 2 = (c + s) % 2 := by omega
  rw [e, ← hm, ← hy] at hv2
  rw [← hm, ← hx] at hu2
  have h2 := edist_le_two_of_few hk (u := u') (v := v') (c := (c + s) % 2) (Nat.mod_lt _ (by omega)) (by omega)
  have h3 : (SG (2 * k + r) k).edist u v ≤ (s : ℕ∞) + (2 + (t : ℕ∞)) := by
    refine (SimpleGraph.edist_triangle (v := u')).trans (add_le_add hu1 ?_)
    refine (SimpleGraph.edist_triangle (v := v')).trans (add_le_add h2 ?_)
    rw [SimpleGraph.edist_comm]
    exact hv1
  refine h3.trans (le_of_eq ?_)
  have h4 : s + (2 + t) = T + 1 + 1 := by omega
  exact_mod_cast h4

/-- **Theorem 4.3 of the note**: `D(SG(2k+r,k)) ≤ ⌈k/⌊r/2⌋⌉ + 1` for `k ≥ 1` and `r ≥ 2`. -/
theorem upper : stmt_upper := by
  intro k r hk hr
  rw [SimpleGraph.ediam_le_iff]
  intro u v
  obtain ⟨T, hT⟩ : ∃ T, T + 1 = (k + r / 2 - 1) / (r / 2) := by
    have h1 : 1 ≤ (k + r / 2 - 1) / (r / 2) := Nat.div_pos (by omega) (by omega)
    exact ⟨(k + r / 2 - 1) / (r / 2) - 1, by omega⟩
  have hkT : k ≤ (T + 1) * (r / 2) := by
    have h1 := Nat.div_add_mod (k + r / 2 - 1) (r / 2)
    have h2 := Nat.mod_lt (k + r / 2 - 1) (show 0 < r / 2 by omega)
    rw [← hT, Nat.mul_comm] at h1
    omega
  rw [← hT]
  have hu := cnt_in_add u.1
  rw [u.2.1] at hu
  have hv := cnt_in_add v.1
  rw [v.2.1] at hv
  -- for `c = 0` or `c = 1`, the elements of `u` in the class `c` and of `v` in the class `c + T` number at most `k`
  rcases Nat.mod_two_eq_zero_or_one T with h0 | h0
  · have e0 : (0 + T) % 2 = 0 := by omega
    have e1 : (1 + T) % 2 = 1 := by omega
    rcases le_total (cnt (In u.1 0) + cnt (In v.1 0)) k with h | h
    · exact edist_le_of_class hk hr hkT (c := 0) (by omega) (by rw [e0]; exact h)
    · exact edist_le_of_class hk hr hkT (c := 1) (by omega) (by rw [e1]; omega)
  · have e0 : (0 + T) % 2 = 1 := by omega
    have e1 : (1 + T) % 2 = 0 := by omega
    rcases le_total (cnt (In u.1 0) + cnt (In v.1 1)) k with h | h
    · exact edist_le_of_class hk hr hkT (c := 0) (by omega) (by rw [e0]; exact h)
    · exact edist_le_of_class hk hr hkT (c := 1) (by omega) (by rw [e1]; omega)

/-- **Consequences of Theorem 4.3**: `D < 2k/r + 2` for even `r`, `D < 2k/(r-1) + 2` for odd `r`, and `D < 3k/r + 2`
for every `r ≥ 2`. -/
theorem upper_cor : stmt_upper_cor := by
  intro k r hk hr
  have h1 : (SG (2 * k + r) k).diam ≤ (k + r / 2 - 1) / (r / 2) + 1 :=
    ENat.toNat_le_toNat (upper k r hk hr) (ENat.natCast_ne_top _)
  obtain ⟨m, hm⟩ : ∃ m, m = r / 2 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = (k + r / 2 - 1) / (r / 2) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (SG (2 * k + r) k).diam := ⟨_, rfl⟩
  rw [← hC, ← hD] at h1
  rw [← hD]
  rw [← hm] at hC
  have hC1 : m * C ≤ k + m - 1 := by
    rw [hC]
    exact Nat.mul_div_le _ _
  have key : 2 * m * D < 2 * k + 2 * (2 * m) := by
    have h2 : 2 * m * D ≤ 2 * (m * C) + 2 * m := by
      refine (Nat.mul_le_mul_left (2 * m) h1).trans (le_of_eq ?_)
      ring
    omega
  have hC2 : C ≤ k := by
    rcases Nat.eq_zero_or_pos C with h0 | h0
    · omega
    · obtain ⟨l, rfl⟩ : ∃ l, C = l + 1 := ⟨C - 1, by omega⟩
      have h2 : m * (l + 1) = m * l + m := by ring
      have h3 : l ≤ m * l := Nat.le_mul_of_pos_left l (by omega)
      omega
  rcases Nat.even_or_odd' r with ⟨m', h | h⟩
  · have hmr : r = 2 * m := by omega
    rw [hmr]
    refine ⟨fun _ => key, fun ho => absurd ho (Nat.not_odd_iff_even.mpr ⟨m, by omega⟩), by omega⟩
  · have hmr : r = 2 * m + 1 := by omega
    rw [hmr]
    refine ⟨fun he => absurd he (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩), fun _ => ?_, ?_⟩
    · rw [Nat.add_sub_cancel]
      exact key
    · have h5 : (2 * m + 1) * D = 2 * m * D + D := by ring
      omega

end SGDiam.Mono
