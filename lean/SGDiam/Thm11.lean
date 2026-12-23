import SGDiam.DrumDist

/-!
# Theorem 1.1 of the note for every `k ≥ 1`, from `STDrumIso k`

* `sec3_arith`, `sec3_upper`, `qpot_le`: the upper bound of Section 3 of the note in the form `4R ≤ 3h`, with `R` the
  distance of two classes, derived by `omega` from `R ≤ X₁, …, R ≤ X₄` and the definition of `β`; this takes the
  place of the note's summation `X₁ + X₂ + X₃ + X₄ = 3h - 2 + β(Δ) + β(h - Δ)` and its case analysis on `k mod 4`;
* `exists_far`: the pairs of the table in Section 3, which give `R = ⌈3k/4⌉`;
* `reducedDiam`: `D(D'_h) = ⌈3(h-1)/4⌉` for `h ≥ 2`;
* `diam_eq_of_iso`: isomorphic graphs have the same diameter;
* `thm11`: Theorem 1.1 for every `k ≥ 1`, from `STDrumIso k`.
-/

namespace SGDiam

open SGCrit

/-- The arithmetic of the upper bound in Section 3 of the note, with `s = a`, `t`, `c = Δ`, `b₁ = β(Δ)`,
`b₂ = β(h - Δ)` and the four terms `X₁ = s + c`, `X₂ = h - 1 - t + b₁`, `X₃ = t + h - c`, `X₄ = h - 1 - s + b₂`. -/
theorem sec3_arith (h s t c b1 b2 R : ℕ) (hc : c ≤ h)
    (hb1 : (c = 0 ∧ b1 = 0) ∨ (c % 2 = 1 ∧ b1 = 1) ∨ (c ≠ 0 ∧ c % 2 = 0 ∧ b1 = 2))
    (hb2 : (h - c = 0 ∧ b2 = 0) ∨ ((h - c) % 2 = 1 ∧ b2 = 1) ∨ (h - c ≠ 0 ∧ (h - c) % 2 = 0 ∧ b2 = 2))
    (h1 : R ≤ s + c) (h2 : R + t + 1 ≤ h + b1) (h3 : R ≤ t + (h - c)) (h4 : R + s + 1 ≤ h + b2) :
    4 * R ≤ 3 * h := by
  omega

theorem sec3_upper {h a b j l : ℕ} (ha : a < h) (hb : b < h) (hj : j < 2 * h) (hl : l < 2 * h) :
    4 * min (drumFormula h a j b l) (drumFormula h a j (h - (b + 1)) ((l + h) % (2 * h))) ≤ 3 * h := by
  have hc := colDist_le hj hl
  have hR1 := min_le_left (drumFormula h a j b l) (drumFormula h a j (h - (b + 1)) ((l + h) % (2 * h)))
  have hR2 := min_le_right (drumFormula h a j b l) (drumFormula h a j (h - (b + 1)) ((l + h) % (2 * h)))
  generalize min (drumFormula h a j b l) (drumFormula h a j (h - (b + 1)) ((l + h) % (2 * h))) = R at hR1 hR2 ⊢
  unfold drumFormula at hR1 hR2
  rw [colDist_antipode hj hl] at hR2
  have hb1 := beta_spec (colDist h j l)
  have hb2 := beta_spec (h - colDist h j l)
  generalize colDist h j l = c at hR1 hR2 hb1 hb2 hc
  generalize beta c = b1 at hR1 hb1
  generalize beta (h - c) = b2 at hR2 hb2
  obtain ⟨r1, r23⟩ := le_min_iff.mp hR1
  obtain ⟨r2, r3⟩ := le_min_iff.mp r23
  obtain ⟨r4, r56⟩ := le_min_iff.mp hR2
  obtain ⟨r5, r6⟩ := le_min_iff.mp r56
  clear hR1 hR2 r23 r56
  refine sec3_arith h (max a b - min a b) (max (a + b) (h - 1) - min (a + b) (h - 1)) c b1 b2 R hc hb1 hb2
    ?_ ?_ ?_ ?_
  · clear hb1 hb2 r2 r3 r4 r5 r6
    omega
  · clear hb1 hb2 r1 r4 r5 r6
    omega
  · clear hb1 hb2 r1 r2 r3 r5 r6
    omega
  · clear hb1 hb2 r1 r2 r3 r4
    omega

/-- The upper bound of Section 3: every distance in `D'_h` is at most `⌈3(h-1)/4⌉`. -/
theorem qpot_le {h : ℕ} (u v : Fin h × Fin (2 * h)) :
    qpot h v (Quotient.mk (drumSetoid h) u) ≤ noteFormula (h - 1) := by
  have hu := u.1.isLt
  have key := sec3_upper u.1.isLt v.1.isLt u.2.isLt v.2.isLt
  rw [qpot_mk]
  change min (drumFormula h u.1.val u.2.val v.1.val v.2.val)
      (drumFormula h u.1.val u.2.val (h - (v.1.val + 1)) ((v.2.val + h) % (2 * h))) ≤ noteFormula (h - 1)
  unfold noteFormula
  omega

/-- The pairs of the table in Section 3 (with `k = h - 1 = 4q + r`, layers `3q + r` and `m = 2q + ⌈r/2⌉`, columns `0`
and `m`) are at distance at least `⌈3(h-1)/4⌉`. -/
theorem exists_far {h : ℕ} (h2 : 2 ≤ h) :
    ∃ u v : Fin h × Fin (2 * h), noteFormula (h - 1) ≤ qpot h v (Quotient.mk (drumSetoid h) u) := by
  obtain ⟨q, r, hr, hq⟩ : ∃ q r, r < 4 ∧ h - 1 = 4 * q + r :=
    ⟨(h - 1) / 4, (h - 1) % 4, Nat.mod_lt _ (by omega), (Nat.div_add_mod (h - 1) 4).symm⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * q + (r + 1) / 2 := ⟨_, rfl⟩
  have hmh : m < h := by omega
  refine ⟨(⟨3 * q + r, by omega⟩, ⟨0, by omega⟩), (⟨m, hmh⟩, ⟨m, by omega⟩), ?_⟩
  rw [qpot_mk]
  change noteFormula (h - 1) ≤ min (drumFormula h (3 * q + r) 0 m m)
    (drumFormula h (3 * q + r) 0 (h - (m + 1)) ((m + h) % (2 * h)))
  rw [colShift_lt hmh]
  have e1 : colDist h 0 m = m := by unfold colDist; omega
  have e2 : colDist h 0 (m + h) = h - m := by unfold colDist; omega
  have hb1 := beta_spec m
  have hb2 := beta_spec (h - m)
  unfold drumFormula noteFormula
  rw [e1, e2]
  refine le_min (le_min ?_ (le_min ?_ ?_)) (le_min ?_ (le_min ?_ ?_))
  all_goals omega

/-- **Section 3 of the note**: `D(D'_h) = ⌈3(h-1)/4⌉` for `h ≥ 2`. -/
theorem reducedDiam : stmt_reducedDiam := by
  intro h h2
  have hle : (reducedDrum h).ediam ≤ (noteFormula (h - 1) : ℕ∞) := by
    apply SimpleGraph.ediam_le_of_edist_le
    intro p q
    obtain ⟨u, rfl⟩ := Quotient.exists_rep p
    obtain ⟨v, rfl⟩ := Quotient.exists_rep q
    rw [reducedDrum_edist]
    exact_mod_cast qpot_le u v
  have hge : (noteFormula (h - 1) : ℕ∞) ≤ (reducedDrum h).ediam := by
    obtain ⟨u, v, huv⟩ := exists_far h2
    calc (noteFormula (h - 1) : ℕ∞)
        ≤ ((min (drumDist h u v) (drumDist h u (drumGam h v)) : ℕ) : ℕ∞) := by exact_mod_cast huv
      _ = (reducedDrum h).edist (Quotient.mk (drumSetoid h) u) (Quotient.mk (drumSetoid h) v) :=
          (reducedDrum_edist u v).symm
      _ ≤ (reducedDrum h).ediam := SimpleGraph.edist_le_ediam
  rw [SimpleGraph.diam, le_antisymm hle hge, ENat.toNat_natCast]

theorem edist_iso_le {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (u v : V) :
    G'.edist (e u) (e v) ≤ G.edist u v := by
  by_cases h : G.edist u v = ⊤
  · rw [h]
    exact le_top
  · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top h
    rw [← hp]
    have h1 := SimpleGraph.edist_le (p.map e.toHom)
    rw [SimpleGraph.Walk.length_map] at h1
    exact h1

/-- Isomorphic graphs have the same diameter. -/
theorem diam_eq_of_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G.diam = G'.diam := by
  have h1 : G.ediam ≤ G'.ediam := by
    apply SimpleGraph.ediam_le_of_edist_le
    intro u v
    calc G.edist u v = G.edist (e.symm (e u)) (e.symm (e v)) := by simp
      _ ≤ G'.edist (e u) (e v) := edist_iso_le e.symm (e u) (e v)
      _ ≤ G'.ediam := SimpleGraph.edist_le_ediam
  have h2 : G'.ediam ≤ G.ediam := by
    apply SimpleGraph.ediam_le_of_edist_le
    intro u v
    calc G'.edist u v = G'.edist (e (e.symm u)) (e (e.symm v)) := by simp
      _ ≤ G.edist (e.symm u) (e.symm v) := edist_iso_le e (e.symm u) (e.symm v)
      _ ≤ G.ediam := SimpleGraph.edist_le_ediam
  rw [SimpleGraph.diam, SimpleGraph.diam, le_antisymm h1 h2]

/-- **Theorem 1.1 of the note for every `k ≥ 1`**, from `STDrumIso k` (Theorem 2.1 of the note, proved for every
`k ≥ 1` in `SGDiam.DrumIso`). -/
theorem thm11 : stmt_thm11 := by
  rintro k hk ⟨e⟩
  rw [diam_eq_of_iso e, reducedDiam (k + 1) (by omega), Nat.add_sub_cancel]

end SGDiam
