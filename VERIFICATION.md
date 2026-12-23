# Verification summary

| Check | Result |
|---|---|
| Forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide` as a tactic) in the 17 Lean files | 0 |
| Final build `build_final`: modules with exit code 0 | 17/17 |
| Compiler output (errors or warnings) of the 16 library modules | none |
| `#print axioms` lines of `AxiomsCheck/SGDiamAxioms.lean` within `[propext, Classical.choice, Quot.sound]` | 12/12 |
| Lean files whose SHA-256 equals the hash recorded by the build | 17/17 |
| `SGCrit/Spec.lean`, `SGCrit/Basic.lean` byte-identical to the Lean record of the note "Edges at regular vertices of Schrijver graphs are critical" | 2/2 |

## Lean sources (2766 lines)

| File | Lines | SHA-256 |
|---|---:|---|
| `lean/SGCrit/Spec.lean` | 72 | `8afebd3c340c5df6f4e3bda7fb66440d2914005bc6c6111280345d5d9b5c821a` |
| `lean/SGCrit/Basic.lean` | 143 | `c0faea480b33914ae61a5728de6aa7ae08c1c1c90e0151880a8f8a9ea9b1e645` |
| `lean/SGDiam/Spec.lean` | 101 | `da77db00ab1e9398db1f4fd6b0d22459b8394694f8a11fad6c9b11b6b61ab30b` |
| `lean/SGDiam/Gen.lean` | 261 | `992981bdcc14bf37cdfdc864691de78e2e040367c54d0ce8a6eb67dedb804614` |
| `lean/SGDiam/DrumSpec.lean` | 132 | `2da004bf2dfa444d3f92b42af8b7948e4943d631cb668a9865098f532d508c6c` |
| `lean/SGDiam/BFS.lean` | 325 | `aac90f666940bd4a291df609c6b7193f6ce80178157865678ab49791510e685a` |
| `lean/SGDiam/DrumDist.lean` | 415 | `afde08cd5bd59be92cd27b55c23d8b103590a5f386af57877cdee80227b56448` |
| `lean/SGDiam/IsoSpec.lean` | 25 | `fd1e514db4b7dc63092e2920ed19fad3dad8232c34ea0a8b5901b2e6468f5349` |
| `lean/SGDiam/Rot.lean` | 109 | `bd91622db7a9f5b7bc7baa0d7ab4ce418b1215c67fe2c796877c6c82bd001fed` |
| `lean/SGDiam/Thm11.lean` | 143 | `c2a802580e0a60588d765655cbe4ebbaa1504a8606ebe8420a846aea3a671ecf` |
| `lean/SGDiam/Check.lean` | 96 | `d73f9527cec08bab016da81fe2a8d49182105a9de098eb590b3542965e2ac6ef` |
| `lean/SGDiam/DrumIso.lean` | 753 | `abeb5684c4bd45c141b02495b267be9b9f9cd9bf766625efcda35a0e3c39bdeb` |
| `lean/SGDiam/Small.lean` | 62 | `ad1d113d6f663c9209d1ff175ebbcd47cfbdcc9537478b22fd8fd94de2657388` |
| `lean/SGDiam/Big.lean` | 41 | `e90f7de655d1e991398734a383d40d0287ee2ab5e2609251362151f0b29569e7` |
| `lean/SGDiam/Main.lean` | 58 | `d06095a7ba1cbe98fa3b54c06521b3b3b87368a6111c766132b18bc4e6752205` |
| `lean/SGDiam.lean` | 12 | `4ed72e14ce14907ac5754e62538824e777f9a013d37f8094a6f31cd3553efe2a` |
| `lean/AxiomsCheck/SGDiamAxioms.lean` | 18 | `51be72f5f1280a8f017ea550f3a7bfd06b2094e7ab4750c7faa894a18eb8e97f` |

## Build configuration

| File | SHA-256 |
|---|---|
| `lean/lakefile.toml` | `ef00d69e478dd372e62fcb843db7dec6104714fb9801d8ff4e99bac369280815` |
| `lean/lean-toolchain` | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` |
