import SGDiam.Spec

/-!
# Monotonicity of `D(SG(2k+r,k))` in `r`, and Section 1 of the note: statements

Conjecture 1 of Ledezma, Pastine, Torres and Valencia-Pabon says that `D(SG(2k+r,k))` is non-increasing in `r` for
`r ≥ 1`. The note proves it for `1 ≤ r ≤ 2` (Theorems 1.1 and 1.3) and for `r ≥ 2`, `k ≤ 3r + 4` (Theorem 1.2).

* `stmt_thm12`: Theorem 1.2 of the note.
* `stmt_conj1_cases`: these cases together: `D(SG(2k+r+1,k)) ≤ D(SG(2k+r,k))` if `r ≥ 1` and (`r ≤ 2` or `k ≤ 3r + 4`).
* `stmt_r1`: `D(SG(2k+1,k)) = k` and `D(SG(2k+1,k)) - D(SG(2k+2,k)) = ⌊k/4⌋` (Section 1 of the note).
* `stmt_r1_cycle`: `SG(2k+1,k)` is the cycle `C_{2k+1}` (Section 1 of the note).
* `stmt_compare`: the value in equation (1) and the one in Theorem 1.1 agree unless `k ≡ 2 (mod 4)`, when (1) is one
  less (Section 1 of the note).
* `stmt_connected`: `SG(n,k)` is connected for `n ≥ 2k ≥ 2`. Mathlib's `SimpleGraph.diam` is `0` for a disconnected
  graph; so the values in the statements above are the usual diameters.

Proofs: `SGDiam.Mono.Thm12` and `SGDiam.Mono.Cases`, with no named input. (The introduction of the note adds finitely
many cases of Conjecture 1 that are decided by computed diameters; they are not part of `stmt_conj1_cases`.)
-/

namespace SGDiam

open SGCrit

/-- **Theorem 1.2 of the note**: if `r ≥ 2` and `k ≤ 3r + 4`, then `D(SG(2k+r+1,k)) ≤ D(SG(2k+r,k))`. -/
def stmt_thm12 : Prop :=
  ∀ k r : ℕ, 1 ≤ k → 2 ≤ r → k ≤ 3 * r + 4 → (SG (2 * k + r + 1) k).diam ≤ (SG (2 * k + r) k).diam

/-- Conjecture 1 of Ledezma, Pastine, Torres and Valencia-Pabon in the cases that follow from Theorems 1.1, 1.2 and
1.3 of the note: `r ≥ 1` and (`r ≤ 2` or `k ≤ 3r + 4`). -/
def stmt_conj1_cases : Prop :=
  ∀ k r : ℕ, 1 ≤ k → 1 ≤ r → (r ≤ 2 ∨ k ≤ 3 * r + 4) →
    (SG (2 * k + r + 1) k).diam ≤ (SG (2 * k + r) k).diam

/-- Section 1 of the note: `D(SG(2k+1,k)) = k` and `D(SG(2k+1,k)) - D(SG(2k+2,k)) = ⌊k/4⌋` for every `k ≥ 1` (the
second statement is written as a sum). -/
def stmt_r1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → (SG (2 * k + 1) k).diam = k ∧ (SG (2 * k + 1) k).diam = (SG (2 * k + 2) k).diam + k / 4

/-- Section 1 of the note: `SG(2k+1,k)` is the cycle `C_{2k+1}`: there is a bijection from its vertices to the positions
`0, …, 2k` of the cycle under which adjacent vertices are exactly those at consecutive positions. -/
def stmt_r1_cycle : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ e : SGVert (2 * k + 1) k ≃ Fin (2 * k + 1),
    ∀ u v, (SG (2 * k + 1) k).Adj u v ↔ (e v = cycSucc (e u) ∨ e u = cycSucc (e v))

/-- Section 1 of the note: the value `⌊3k/4⌋ + (k mod 2)` of equation (1) is one less than `⌈3k/4⌉` if
`k ≡ 2 (mod 4)`, and equal to it otherwise. -/
def stmt_compare : Prop :=
  ∀ k : ℕ, (k % 4 = 2 → publishedFormula k + 1 = noteFormula k) ∧ (k % 4 ≠ 2 → publishedFormula k = noteFormula k)

/-- `SG(n,k)` is connected for `n ≥ 2k ≥ 2`. -/
def stmt_connected : Prop :=
  ∀ n k : ℕ, 1 ≤ k → 2 * k ≤ n → (SG n k).Connected

end SGDiam
