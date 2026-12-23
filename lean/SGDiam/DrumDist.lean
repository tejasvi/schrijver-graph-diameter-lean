import SGDiam.DrumSpec
import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Lemma 2.2 and the distance formula (3) of the note

`drumFormula`, the right-hand side of Lemma 2.2, changes by at most one along every edge of `D_h` (`formula_lip`),
drops by one along some edge at every vertex other than the target (`formula_desc`), and vanishes only at the target
(`drumDist_eq_zero`). A function with these three properties is the distance to the target
(`edist_eq_of_potential`). This gives Lemma 2.2 (`lem22`). Applied on `D'_h` to the function
`qpot h v : [u] ↦ min (drumDist h u v) (drumDist h u (γ v))` of the class `[u]` of `u`, it gives the formula (3)
(`quot`). These local checks replace the note's case analysis of a shortest path; the statements are those of the
note.
-/

namespace SGDiam

open SGCrit

/-! ### A potential that is `1`-Lipschitz and drops along some edge is the distance -/

theorem edist_eq_of_potential {V : Type*} (G : SimpleGraph V) (b : V) (φ : V → ℕ)
    (hz : ∀ x, φ x = 0 → x = b) (hb : φ b = 0) (hlip : ∀ x y, G.Adj x y → φ x ≤ φ y + 1)
    (hdesc : ∀ x, 0 < φ x → ∃ y, G.Adj x y ∧ φ y + 1 ≤ φ x) (x : V) :
    G.edist x b = φ x := by
  have hwalk : ∀ {u v : V} (p : G.Walk u v), φ u ≤ p.length + φ v := by
    intro u v p
    induction p with
    | nil => simp
    | cons hadj _ ih =>
      have := hlip _ _ hadj
      rw [SimpleGraph.Walk.length_cons]
      omega
  have hup : ∀ n y, φ y ≤ n → ∃ p : G.Walk y b, p.length ≤ φ y := by
    intro n
    induction n with
    | zero =>
      intro y hy
      obtain rfl := hz y (by omega)
      exact ⟨SimpleGraph.Walk.nil, by simp⟩
    | succ n ih =>
      intro y hy
      rcases Nat.eq_zero_or_pos (φ y) with h0 | h0
      · obtain rfl := hz y h0
        exact ⟨SimpleGraph.Walk.nil, by simp⟩
      · obtain ⟨z, hyz, hz'⟩ := hdesc y h0
        obtain ⟨p, hp⟩ := ih z (by omega)
        exact ⟨SimpleGraph.Walk.cons hyz p, by rw [SimpleGraph.Walk.length_cons]; omega⟩
  obtain ⟨p, hp⟩ := hup (φ x) x le_rfl
  obtain ⟨q, hq⟩ := (show G.Reachable x b from ⟨p⟩).exists_walk_length_eq_edist
  have h1 := hwalk q
  have h2 : (q.length : ℕ∞) ≤ p.length := by
    rw [hq]
    exact SimpleGraph.edist_le p
  have h3 : q.length ≤ p.length := by exact_mod_cast h2
  rw [hb] at h1
  rw [← hq]
  exact_mod_cast (by omega : q.length = φ x)

/-! ### Columns and `β` -/

theorem succ_mod_cases {h j : ℕ} (hj : j < 2 * h) :
    ((j + 1) % (2 * h) = j + 1 ∧ j + 1 < 2 * h) ∨ ((j + 1) % (2 * h) = 0 ∧ j + 1 = 2 * h) := by
  rcases Nat.lt_or_ge (j + 1) (2 * h) with h1 | h1
  · exact Or.inl ⟨Nat.mod_eq_of_lt h1, h1⟩
  · have e : j + 1 = 2 * h := by omega
    exact Or.inr ⟨by rw [e, Nat.mod_self], e⟩

theorem beta_spec (x : ℕ) :
    (x = 0 ∧ beta x = 0) ∨ (x % 2 = 1 ∧ beta x = 1) ∨ (x ≠ 0 ∧ x % 2 = 0 ∧ beta x = 2) := by
  unfold beta
  split_ifs with h0 h1
  · exact Or.inl ⟨h0, rfl⟩
  · exact Or.inr (Or.inl ⟨h1, rfl⟩)
  · exact Or.inr (Or.inr ⟨h0, by omega, rfl⟩)

theorem beta_le (x : ℕ) : beta x ≤ x := by
  rcases beta_spec x with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;> omega

theorem beta_step {x x' : ℕ} (h : x' = x + 1 ∨ x = x' + 1) : beta x ≤ beta x' + 1 := by
  have h1 := beta_spec x
  have h2 := beta_spec x'
  omega

theorem beta_par {x x' : ℕ} (h : (x + x') % 2 = 1) : beta x ≤ beta x' + 1 := by
  have h1 := beta_spec x
  have h2 := beta_spec x'
  omega

theorem colDist_le {h j l : ℕ} (hj : j < 2 * h) (hl : l < 2 * h) : colDist h j l ≤ h := by
  unfold colDist
  omega

theorem colDist_par {h j l : ℕ} (hj : j < 2 * h) (hl : l < 2 * h) : (colDist h j l + j + l) % 2 = 0 := by
  unfold colDist
  omega

theorem colDist_self (h j : ℕ) : colDist h j j = 0 := by
  unfold colDist
  omega

theorem colDist_eq_zero {h j l : ℕ} (hj : j < 2 * h) (hl : l < 2 * h) (h0 : colDist h j l = 0) : j = l := by
  unfold colDist at h0
  omega

theorem colDist_step {h j j' l : ℕ} (hj : j < 2 * h) (hj' : j' < 2 * h) (hl : l < 2 * h)
    (hs : (j + 1 < 2 * h ∧ j' = j + 1) ∨ (j + 1 = 2 * h ∧ j' = 0)) :
    colDist h j' l = colDist h j l + 1 ∨ colDist h j l = colDist h j' l + 1 := by
  unfold colDist
  omega

theorem colDist_desc {h j l : ℕ} (hj : j < 2 * h) (hl : l < 2 * h) (hc : 0 < colDist h j l) :
    ∃ j', j' < 2 * h ∧ ((j + 1 < 2 * h ∧ j' = j + 1) ∨ (j + 1 = 2 * h ∧ j' = 0) ∨ (j' + 1 < 2 * h ∧ j = j' + 1) ∨
      (j' + 1 = 2 * h ∧ j = 0)) ∧ colDist h j' l + 1 = colDist h j l := by
  unfold colDist at hc ⊢
  by_cases hup : (j < l ∧ l - j ≤ h) ∨ (l < j ∧ h < j - l)
  · rcases Nat.lt_or_ge (j + 1) (2 * h) with h1 | h1
    · exact ⟨j + 1, h1, Or.inl ⟨h1, rfl⟩, by omega⟩
    · exact ⟨0, by omega, Or.inr (Or.inl ⟨by omega, rfl⟩), by omega⟩
  · rcases Nat.eq_zero_or_pos j with h1 | h1
    · exact ⟨2 * h - 1, by omega, Or.inr (Or.inr (Or.inr ⟨by omega, h1⟩)), by omega⟩
    · exact ⟨j - 1, by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)), by omega⟩

theorem colDist_next {h l : ℕ} (h1 : 1 ≤ h) (hl : l < 2 * h) :
    ∃ l', l' < 2 * h ∧ (l' = l + 1 ∨ (l + 1 = 2 * h ∧ l' = 0)) ∧ colDist h l' l = 1 := by
  rcases Nat.lt_or_ge (l + 1) (2 * h) with h2 | h2
  · exact ⟨l + 1, h2, Or.inl rfl, by unfold colDist; omega⟩
  · exact ⟨0, by omega, Or.inr ⟨by omega, rfl⟩, by unfold colDist; omega⟩

theorem colDist_shift {h j l : ℕ} (hj : j < 2 * h) (hl : l < 2 * h) :
    colDist h ((j + h) % (2 * h)) ((l + h) % (2 * h)) = colDist h j l := by
  rcases Nat.lt_or_ge j h with h1 | h1 <;> rcases Nat.lt_or_ge l h with h2 | h2
  · rw [colShift_lt h1, colShift_lt h2]; unfold colDist; omega
  · rw [colShift_lt h1, colShift_ge h2 hl]; unfold colDist; omega
  · rw [colShift_ge h1 hj, colShift_lt h2]; unfold colDist; omega
  · rw [colShift_ge h1 hj, colShift_ge h2 hl]; unfold colDist; omega

theorem colDist_antipode {h j l : ℕ} (hj : j < 2 * h) (hl : l < 2 * h) :
    colDist h j ((l + h) % (2 * h)) = h - colDist h j l := by
  rcases Nat.lt_or_ge l h with h2 | h2
  · rw [colShift_lt h2]; unfold colDist; omega
  · rw [colShift_ge h2 hl]; unfold colDist; omega

/-! ### `drumFormula` along the edges of `D_h` -/

/-- Adjacency in `D_h` on the coordinates (layer, column). -/
def NatAdj (h a j a' j' : ℕ) : Prop :=
  (a = a' ∧ ((j + 1 < 2 * h ∧ j' = j + 1) ∨ (j + 1 = 2 * h ∧ j' = 0) ∨ (j' + 1 < 2 * h ∧ j = j' + 1) ∨
      (j' + 1 = 2 * h ∧ j = 0))) ∨
    (j = j' ∧ (a' = a + 1 ∨ a = a' + 1)) ∨
    (a = a' ∧ (a = 0 ∨ a + 1 = h) ∧ (j + j') % 2 = 1)

/-- `drumFormula` changes by at most one along an edge. -/
theorem formula_lip {h a j a' j' b l : ℕ} (ha : a < h) (ha' : a' < h) (hb : b < h) (hj : j < 2 * h)
    (hj' : j' < 2 * h) (hl : l < 2 * h) (hadj : NatAdj h a j a' j') :
    drumFormula h a j b l ≤ drumFormula h a' j' b l + 1 := by
  unfold NatAdj at hadj
  rcases hadj with ⟨rfl, hs⟩ | ⟨rfl, hs⟩ | ⟨rfl, hend, hpar⟩
  · have hc : colDist h j' l = colDist h j l + 1 ∨ colDist h j l = colDist h j' l + 1 := by
      rcases hs with hs | hs | hs | hs
      · exact colDist_step hj hj' hl (Or.inl hs)
      · exact colDist_step hj hj' hl (Or.inr hs)
      · exact (colDist_step hj' hj hl (Or.inl hs)).symm
      · exact (colDist_step hj' hj hl (Or.inr hs)).symm
    have hb1 := beta_step hc
    unfold drumFormula
    omega
  · unfold drumFormula
    omega
  · have p1 := colDist_par hj hl
    have p2 := colDist_par hj' hl
    have hb1 := beta_par (x := colDist h j l) (x' := colDist h j' l) (by omega)
    have hb2 := beta_le (colDist h j' l)
    unfold drumFormula
    omega

/-- At a vertex other than the target, `drumFormula` drops by one along some edge. -/
theorem formula_desc {h a j b l : ℕ} (ha : a < h) (hb : b < h) (hj : j < 2 * h) (hl : l < 2 * h)
    (hpos : 0 < drumFormula h a j b l) :
    ∃ a' j', a' < h ∧ j' < 2 * h ∧ NatAdj h a j a' j' ∧
      drumFormula h a' j' b l + 1 ≤ drumFormula h a j b l := by
  have hc := colDist_le hj hl
  have hpar := colDist_par hj hl
  have hβ := beta_spec (colDist h j l)
  have hβ0 := beta_spec 0
  have hβ1 := beta_spec 1
  unfold NatAdj
  unfold drumFormula at hpos ⊢
  by_cases hT1 : max a b - min a b + colDist h j l ≤ a + b + beta (colDist h j l) ∧
      max a b - min a b + colDist h j l ≤ (h - 1 - a) + (h - 1 - b) + beta (colDist h j l)
  · rcases lt_trichotomy a b with hab | rfl | hab
    · exact ⟨a + 1, j, by omega, hj, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩), by omega⟩
    · obtain ⟨j', hj', hadj, hd⟩ := colDist_desc hj hl (by omega)
      exact ⟨a, j', ha, hj', Or.inl ⟨rfl, hadj⟩, by omega⟩
    · exact ⟨a - 1, j, by omega, hj, Or.inr (Or.inl ⟨rfl, Or.inr (by omega)⟩), by omega⟩
  · by_cases hT2 : a + b + beta (colDist h j l) ≤ (h - 1 - a) + (h - 1 - b) + beta (colDist h j l)
    · rcases Nat.eq_zero_or_pos a with rfl | ha0
      · rcases hβ with ⟨h0, hb0⟩ | ⟨h1, hb1⟩ | ⟨h0, h1, hb2⟩
        · exact (hT1 ⟨by omega, by omega⟩).elim
        · refine ⟨0, l, ha, hl, Or.inr (Or.inr ⟨rfl, Or.inl rfl, by omega⟩), ?_⟩
          rw [colDist_self]
          omega
        · obtain ⟨l', hl', hs, e⟩ := colDist_next (by omega) hl
          refine ⟨0, l', ha, hl', Or.inr (Or.inr ⟨rfl, Or.inl rfl, by omega⟩), ?_⟩
          rw [e]
          omega
      · exact ⟨a - 1, j, by omega, hj, Or.inr (Or.inl ⟨rfl, Or.inr (by omega)⟩), by omega⟩
    · rcases Nat.lt_or_ge (a + 1) h with ha1 | ha1
      · exact ⟨a + 1, j, ha1, hj, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩), by omega⟩
      · rcases hβ with ⟨h0, hb0⟩ | ⟨h1, hb1⟩ | ⟨h0, h1, hb2⟩
        · exact (hT1 ⟨by omega, by omega⟩).elim
        · refine ⟨a, l, ha, hl, Or.inr (Or.inr ⟨rfl, Or.inr (by omega), by omega⟩), ?_⟩
          rw [colDist_self]
          omega
        · obtain ⟨l', hl', hs, e⟩ := colDist_next (by omega) hl
          refine ⟨a, l', ha, hl', Or.inr (Or.inr ⟨rfl, Or.inr (by omega), by omega⟩), ?_⟩
          rw [e]
          omega

/-! ### `D_h` -/

theorem natAdj_of_adj {h : ℕ} {x y : Fin h × Fin (2 * h)} (hxy : (drum h).Adj x y) :
    NatAdj h x.1.val x.2.val y.1.val y.2.val := by
  have hx := x.2.isLt
  have hy := y.2.isLt
  rw [drum, SimpleGraph.fromRel_adj] at hxy
  obtain ⟨-, hr | hr⟩ := hxy
  · unfold drumRel at hr
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · have e1 := congrArg Fin.val h1
      rcases succ_mod_cases hx with ⟨e, h4⟩ | ⟨e, h4⟩
      · rw [e] at h2
        exact Or.inl ⟨e1, Or.inl ⟨h4, h2.symm⟩⟩
      · rw [e] at h2
        exact Or.inl ⟨e1, Or.inr (Or.inl ⟨h4, h2.symm⟩)⟩
    · exact Or.inr (Or.inl ⟨congrArg Fin.val h1, Or.inl h2.symm⟩)
    · exact Or.inr (Or.inr ⟨congrArg Fin.val h1, h2, h3⟩)
  · unfold drumRel at hr
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · have e1 := congrArg Fin.val h1
      rcases succ_mod_cases hy with ⟨e, h4⟩ | ⟨e, h4⟩
      · rw [e] at h2
        exact Or.inl ⟨e1.symm, Or.inr (Or.inr (Or.inl ⟨h4, h2.symm⟩))⟩
      · rw [e] at h2
        exact Or.inl ⟨e1.symm, Or.inr (Or.inr (Or.inr ⟨h4, h2.symm⟩))⟩
    · exact Or.inr (Or.inl ⟨(congrArg Fin.val h1).symm, Or.inr h2.symm⟩)
    · have e1 := congrArg Fin.val h1
      exact Or.inr (Or.inr ⟨e1.symm, by omega, by omega⟩)

theorem adj_of_natAdj {h : ℕ} {x y : Fin h × Fin (2 * h)} (hne : x ≠ y)
    (hn : NatAdj h x.1.val x.2.val y.1.val y.2.val) : (drum h).Adj x y := by
  rw [drum, SimpleGraph.fromRel_adj]
  refine ⟨hne, ?_⟩
  unfold drumRel
  unfold NatAdj at hn
  rcases hn with ⟨h1, h2 | h2 | h2 | h2⟩ | ⟨h1, h2 | h2⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl (Or.inl ⟨Fin.ext h1, by rw [Nat.mod_eq_of_lt h2.1]; exact h2.2.symm⟩)
  · exact Or.inl (Or.inl ⟨Fin.ext h1, by rw [h2.1, Nat.mod_self]; exact h2.2.symm⟩)
  · exact Or.inr (Or.inl ⟨Fin.ext h1.symm, by rw [Nat.mod_eq_of_lt h2.1]; exact h2.2.symm⟩)
  · exact Or.inr (Or.inl ⟨Fin.ext h1.symm, by rw [h2.1, Nat.mod_self]; exact h2.2.symm⟩)
  · exact Or.inl (Or.inr (Or.inl ⟨Fin.ext h1, h2.symm⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨Fin.ext h1.symm, h2.symm⟩))
  · exact Or.inl (Or.inr (Or.inr ⟨Fin.ext h1, h2, h3⟩))

theorem drumDist_lip {h : ℕ} {x y : Fin h × Fin (2 * h)} (hxy : (drum h).Adj x y)
    (w : Fin h × Fin (2 * h)) : drumDist h x w ≤ drumDist h y w + 1 :=
  formula_lip x.1.isLt y.1.isLt w.1.isLt x.2.isLt y.2.isLt w.2.isLt (natAdj_of_adj hxy)

theorem drumDist_desc {h : ℕ} (x w : Fin h × Fin (2 * h)) (hpos : 0 < drumDist h x w) :
    ∃ y, (drum h).Adj x y ∧ drumDist h y w + 1 ≤ drumDist h x w := by
  obtain ⟨a', j', ha', hj', hadj, hlt⟩ := formula_desc x.1.isLt w.1.isLt x.2.isLt w.2.isLt hpos
  refine ⟨(⟨a', ha'⟩, ⟨j', hj'⟩), adj_of_natAdj (fun hxy => ?_) hadj, hlt⟩
  have e1 : x.1.val = a' := congrArg (fun z : Fin h × Fin (2 * h) => z.1.val) hxy
  have e2 : x.2.val = j' := congrArg (fun z : Fin h × Fin (2 * h) => z.2.val) hxy
  rw [← e1, ← e2] at hlt
  omega

theorem drumDist_eq_zero {h : ℕ} {x w : Fin h × Fin (2 * h)} (h0 : drumDist h x w = 0) : x = w := by
  have hx1 := x.1.isLt
  have hw1 := w.1.isLt
  have hβ := beta_spec (colDist h x.2.val w.2.val)
  unfold drumDist drumFormula at h0
  have e1 : x.1.val = w.1.val := by omega
  have e2 : colDist h x.2.val w.2.val = 0 := by omega
  exact Prod.ext (Fin.ext e1) (Fin.ext (colDist_eq_zero x.2.isLt w.2.isLt e2))

theorem drumDist_self {h : ℕ} (x : Fin h × Fin (2 * h)) : drumDist h x x = 0 := by
  unfold drumDist drumFormula
  rw [colDist_self]
  omega

theorem drumDist_gam_gam {h : ℕ} (x w : Fin h × Fin (2 * h)) :
    drumDist h (drumGam h x) (drumGam h w) = drumDist h x w := by
  have hx1 := x.1.isLt
  have hw1 := w.1.isLt
  show drumFormula h (h - (x.1.val + 1)) ((x.2.val + h) % (2 * h)) (h - (w.1.val + 1))
      ((w.2.val + h) % (2 * h)) = drumFormula h x.1.val x.2.val w.1.val w.2.val
  unfold drumFormula
  rw [colDist_shift x.2.isLt w.2.isLt]
  omega

theorem drumDist_gam_left {h : ℕ} (x w : Fin h × Fin (2 * h)) :
    drumDist h (drumGam h x) w = drumDist h x (drumGam h w) := by
  conv_lhs => rw [← drumGam_drumGam h w]
  exact drumDist_gam_gam x (drumGam h w)

/-- **Lemma 2.2 of the note**, as an extended distance. -/
theorem drum_edist {h : ℕ} (x w : Fin h × Fin (2 * h)) : (drum h).edist x w = drumDist h x w :=
  edist_eq_of_potential (drum h) w (fun y => drumDist h y w) (fun _ hy => drumDist_eq_zero hy)
    (drumDist_self w) (fun _ _ hyz => drumDist_lip hyz w) (fun y hy => drumDist_desc y w hy) x

/-- **Lemma 2.2 of the note.** -/
theorem lem22 : stmt_lem22 := by
  intro h h2
  have : Nonempty (Fin h × Fin (2 * h)) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hr : ∀ x w, (drum h).Reachable x w := fun x w =>
    SimpleGraph.reachable_of_edist_ne_top (by rw [drum_edist]; exact ENat.natCast_ne_top _)
  refine ⟨⟨hr⟩, fun x w => ?_⟩
  have e := (hr x w).coe_dist_eq_edist
  rw [drum_edist] at e
  exact_mod_cast e

/-! ### `D'_h` -/

/-- `qpot h v` maps the class of `u` to `min (drumDist h u v) (drumDist h u (γ v))`. -/
def qpot (h : ℕ) (v : Fin h × Fin (2 * h)) : Quotient (drumSetoid h) → ℕ :=
  Quotient.lift (fun u => min (drumDist h u v) (drumDist h u (drumGam h v))) (by
    intro u u' huu'
    have huu : u' = u ∨ u' = drumGam h u := huu'
    rcases huu with rfl | rfl
    · rfl
    · show min (drumDist h u v) (drumDist h u (drumGam h v)) =
        min (drumDist h (drumGam h u) v) (drumDist h (drumGam h u) (drumGam h v))
      rw [drumDist_gam_gam, drumDist_gam_left]
      exact min_comm _ _)

theorem qpot_mk (h : ℕ) (v u : Fin h × Fin (2 * h)) :
    qpot h v (Quotient.mk (drumSetoid h) u) = min (drumDist h u v) (drumDist h u (drumGam h v)) :=
  rfl

theorem qpot_lip {h : ℕ} (v : Fin h × Fin (2 * h)) {p q : Quotient (drumSetoid h)}
    (hpq : (reducedDrum h).Adj p q) : qpot h v p ≤ qpot h v q + 1 := by
  rw [reducedDrum, SimpleGraph.fromRel_adj] at hpq
  obtain ⟨-, ⟨u, u', rfl, rfl, hadj⟩ | ⟨u, u', rfl, rfl, hadj⟩⟩ := hpq
  · rw [qpot_mk, qpot_mk]
    have h1 := drumDist_lip hadj v
    have h2 := drumDist_lip hadj (drumGam h v)
    omega
  · rw [qpot_mk, qpot_mk]
    have h1 := drumDist_lip hadj.symm v
    have h2 := drumDist_lip hadj.symm (drumGam h v)
    omega

theorem qpot_desc {h : ℕ} (v : Fin h × Fin (2 * h)) (p : Quotient (drumSetoid h)) (hp : 0 < qpot h v p) :
    ∃ q, (reducedDrum h).Adj p q ∧ qpot h v q + 1 ≤ qpot h v p := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep p
  rw [qpot_mk] at hp
  obtain ⟨w, hw, hxw⟩ : ∃ w, (w = v ∨ w = drumGam h v) ∧
      drumDist h x w = min (drumDist h x v) (drumDist h x (drumGam h v)) := by
    rcases le_total (drumDist h x v) (drumDist h x (drumGam h v)) with hle | hle
    · exact ⟨v, Or.inl rfl, (min_eq_left hle).symm⟩
    · exact ⟨drumGam h v, Or.inr rfl, (min_eq_right hle).symm⟩
  obtain ⟨y, hxy, hy⟩ := drumDist_desc x w (by omega)
  have hfy : min (drumDist h y v) (drumDist h y (drumGam h v)) ≤ drumDist h y w := by
    rcases hw with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hlt : qpot h v (Quotient.mk (drumSetoid h) y) + 1 ≤ qpot h v (Quotient.mk (drumSetoid h) x) := by
    rw [qpot_mk, qpot_mk]
    omega
  refine ⟨Quotient.mk (drumSetoid h) y, ?_, hlt⟩
  rw [reducedDrum, SimpleGraph.fromRel_adj]
  refine ⟨fun heq => ?_, Or.inl ⟨x, y, rfl, rfl, hxy⟩⟩
  rw [heq] at hlt
  omega

theorem qpot_eq_zero {h : ℕ} {v : Fin h × Fin (2 * h)} {p : Quotient (drumSetoid h)} (h0 : qpot h v p = 0) :
    p = Quotient.mk (drumSetoid h) v := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep p
  rw [qpot_mk] at h0
  apply Quotient.sound
  show v = x ∨ v = drumGam h x
  rcases Nat.eq_zero_or_pos (drumDist h x v) with h1 | h1
  · exact Or.inl (drumDist_eq_zero h1).symm
  · have h3 : drumDist h x (drumGam h v) = 0 := by omega
    right
    rw [drumDist_eq_zero h3, drumGam_drumGam]

theorem qpot_self {h : ℕ} (v : Fin h × Fin (2 * h)) : qpot h v (Quotient.mk (drumSetoid h) v) = 0 := by
  rw [qpot_mk, drumDist_self]
  exact Nat.zero_min _

/-- The formula (3) of the note with Lemma 2.2, as an extended distance. -/
theorem reducedDrum_edist {h : ℕ} (u v : Fin h × Fin (2 * h)) :
    (reducedDrum h).edist (Quotient.mk (drumSetoid h) u) (Quotient.mk (drumSetoid h) v) =
      ((min (drumDist h u v) (drumDist h u (drumGam h v)) : ℕ) : ℕ∞) :=
  edist_eq_of_potential (reducedDrum h) (Quotient.mk (drumSetoid h) v) (qpot h v) (fun _ hp => qpot_eq_zero hp)
    (qpot_self v) (fun _ _ hpq => qpot_lip v hpq) (fun p hp => qpot_desc v p hp) (Quotient.mk (drumSetoid h) u)

/-- **Equation (3) of the note.** -/
theorem quot : stmt_quot := by
  intro h h2
  have : Nonempty (Quotient (drumSetoid h)) := ⟨Quotient.mk (drumSetoid h) (⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hr : ∀ p q, (reducedDrum h).Reachable p q := by
    intro p q
    obtain ⟨u, rfl⟩ := Quotient.exists_rep p
    obtain ⟨v, rfl⟩ := Quotient.exists_rep q
    exact SimpleGraph.reachable_of_edist_ne_top (by rw [reducedDrum_edist]; exact ENat.natCast_ne_top _)
  refine ⟨⟨hr⟩, fun u v => ?_⟩
  have e := (hr (Quotient.mk (drumSetoid h) u) (Quotient.mk (drumSetoid h) v)).coe_dist_eq_edist
  rw [reducedDrum_edist] at e
  rw [(lem22 h h2).2 u v, (lem22 h h2).2 u (drumGam h v)]
  exact_mod_cast e

end SGDiam
