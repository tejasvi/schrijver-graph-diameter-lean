import SGDiam.Main
import SGDiam.Thm11
import SGDiam.DrumIso
import SGDiam.R3.Conj
import SGDiam.Mono.Cases
import SGDiam.Mono.Prop41
import SGDiam.Mono.Four
import SGDiam.Mono.Order

/-!
# Diameters of Schrijver graphs: Lean check

Root module. The statements are in `SGDiam.Spec` (finite claims), `SGDiam.DrumSpec` (Theorem 1.1 for every `k ≥ 1`,
from the drum model) and `SGDiam.IsoSpec` (Theorems 2.1 and 1.1 for every `k ≥ 1`, with no named input); the
results are collected in `SGDiam.Main`, `SGDiam.DrumDist` (`lem22`, `quot`), `SGDiam.Thm11` (`reducedDiam`,
`thm11`) and `SGDiam.DrumIso` (`st`, `thm11_all`).

New in version 2 of this record, for the results added in version 2 of the note:

* `SGDiam.SpecR3` and `SGDiam.R3.*`: Theorem 1.3, `D(SG(2k+3,k)) ≤ ⌊2k/3⌋ + 1` (`SGDiam.R3.r3_bound`) and
  `D(SG(2k+3,k)) ≤ D(SG(2k+2,k))` (`SGDiam.R3.conj1_r2`), for every `k ≥ 1`;
* `SGDiam.SpecMono` and `SGDiam.Mono.*`: Theorem 1.2, `D(SG(2k+r+1,k)) ≤ D(SG(2k+r,k))` for `r ≥ 2`, `k ≤ 3r + 4`
  (`SGDiam.Mono.thm12`), the same for `1 ≤ r ≤ 2` and every `k ≥ 1` (`SGDiam.Mono.conj1_cases`), Section 1 on
  `SG(2k+1,k)` and equation (1) (`SGDiam.Mono.r1`: `D(SG(2k+1,k)) = k`; `SGDiam.Mono.cycle`; `SGDiam.Mono.compare`),
  and connectivity (`SGDiam.Mono.connected`);
* `SGDiam.SpecLower` and `SGDiam.Mono.Prop41`: Proposition 4.1, `D(SG(2k+r,k)) ≥ ⌈(k-1)/r⌉ + 1` for `k ≥ 2` and
  `r ≥ 1` (`SGDiam.Mono.prop41`);
* `SGDiam.SpecUpper`, `SGDiam.Mono.Upper`, `SGDiam.Mono.Four` and `SGDiam.Mono.Order`: Theorem 4.3,
  `D(SG(2k+r,k)) ≤ ⌈k/⌊r/2⌋⌉ + 1` for `k ≥ 1` and `r ≥ 2` (`SGDiam.Mono.upper`), Corollary 4.4, `D(SG(2k+r,k)) = 4` for
  `2⌈k/3⌉ ≤ r ≤ k - 3` (`SGDiam.Mono.cor44`), and further consequences (`SGDiam.Mono.upper_cor`, `SGDiam.Mono.order`,
  `SGDiam.Mono.not_three`).

All of them are proved with no named input.
-/
