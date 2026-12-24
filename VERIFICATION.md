# Verification summary

| Check | Result |
|---|---|
| Forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide` as a tactic) in the 37 Lean files | 0 |
| `set_option` lines (all `maxHeartbeats`, in `SGDiam/Big.lean` and `SGDiam/DrumIso.lean`, unchanged since version 1) | 6 |
| Final build `build_final`: modules with exit code 0 | 37/37 |
| Compiler output (errors or warnings) of the 36 library modules | none |
| `#print axioms` lines of `AxiomsCheck/SGDiamAxioms.lean` within `[propext, Classical.choice, Quot.sound]` | 40/40 |
| Lean files whose SHA-256 equals the hash recorded by the build | 37/37 |
| Files of version 1 unchanged (other than the root module, the axiom check and the documentation strings of `Spec` and `Main`) | 13/13 |
| New Lean files in version 2 | 20 |

## Lean sources (6658 lines)

| File | Lines | SHA-256 |
|---|---:|---|
| `lean/SGCrit/Spec.lean` | 72 | `8afebd3c340c5df6f4e3bda7fb66440d2914005bc6c6111280345d5d9b5c821a` |
| `lean/SGCrit/Basic.lean` | 143 | `c0faea480b33914ae61a5728de6aa7ae08c1c1c90e0151880a8f8a9ea9b1e645` |
| `lean/SGDiam/Spec.lean` (changed in version 2) | 104 | `186848b5454f20aab1b6f76274b886b8601848cf04654910f01c5d4da8ee183b` |
| `lean/SGDiam/SpecR3.lean` (new in version 2) | 31 | `d5c978ece4d13f8c6c42a40ff5dc7eb0860727d771a4b577c5b8eb51e6c130b0` |
| `lean/SGDiam/SpecLower.lean` (new in version 2) | 20 | `33dc4cfff0d073874ab90c6ff8a964035efd9f20d1aaf83a65ef7515fe3f1dce` |
| `lean/SGDiam/Gen.lean` | 261 | `992981bdcc14bf37cdfdc864691de78e2e040367c54d0ce8a6eb67dedb804614` |
| `lean/SGDiam/DrumSpec.lean` | 132 | `2da004bf2dfa444d3f92b42af8b7948e4943d631cb668a9865098f532d508c6c` |
| `lean/SGDiam/R3/Model.lean` (new in version 2) | 487 | `6c22d653b5e1535e9025ed28ed3fa4c3ce592865e49582a5c70d3b9369dfdeb0` |
| `lean/SGDiam/Mono/Count.lean` (new in version 2) | 209 | `a05c7da65edecf128c9cbac997281245bb40de0bf1cefcf34fe7401ccd6eeb4c` |
| `lean/SGDiam/BFS.lean` | 325 | `aac90f666940bd4a291df609c6b7193f6ce80178157865678ab49791510e685a` |
| `lean/SGDiam/DrumDist.lean` | 415 | `afde08cd5bd59be92cd27b55c23d8b103590a5f386af57877cdee80227b56448` |
| `lean/SGDiam/IsoSpec.lean` | 25 | `fd1e514db4b7dc63092e2920ed19fad3dad8232c34ea0a8b5901b2e6468f5349` |
| `lean/SGDiam/Mono/Near.lean` (new in version 2) | 498 | `2a0735f603c17b6934a7910fcb2e39c85eaacc7eccd4d07f3c9e3b236a6cb5d7` |
| `lean/SGDiam/Rot.lean` | 109 | `bd91622db7a9f5b7bc7baa0d7ab4ce418b1215c67fe2c796877c6c82bd001fed` |
| `lean/SGDiam/Thm11.lean` | 143 | `c2a802580e0a60588d765655cbe4ebbaa1504a8606ebe8420a846aea3a671ecf` |
| `lean/SGDiam/R3/Walk.lean` (new in version 2) | 134 | `1e08ca7205adb31cc0b38d343f878c882b9f92528433efa707c49662ce05b5dd` |
| `lean/SGDiam/Mono/Lower.lean` (new in version 2) | 217 | `74453c46e436d05230bad24f477d342a05120fa74565e48b1c513c52a1094ca0` |
| `lean/SGDiam/SpecMono.lean` (new in version 2) | 56 | `54830bdb5255ac06d9ecf9cffa1b5c4e7fcd2b611fbe7f40a36051ee1b89aec3` |
| `lean/SGDiam/SpecUpper.lean` (new in version 2) | 57 | `875ae3632e59c2fef3ac3d17b63a017c668ee2de6ded6c225f3f446975f0f1d1` |
| `lean/SGDiam/Check.lean` | 96 | `d73f9527cec08bab016da81fe2a8d49182105a9de098eb590b3542965e2ac6ef` |
| `lean/SGDiam/DrumIso.lean` | 753 | `abeb5684c4bd45c141b02495b267be9b9f9cd9bf766625efcda35a0e3c39bdeb` |
| `lean/SGDiam/R3/Bound.lean` (new in version 2) | 127 | `cb35a04506fd021863300ab63d168fee3b1f3dc6549f7e1ca754f43c9983d794` |
| `lean/SGDiam/Mono/Lift.lean` (new in version 2) | 266 | `fd0d1db871b94693b48ec55da78e5a8af7d16cd7c8a3fbb120523f25a62390c2` |
| `lean/SGDiam/Small.lean` | 62 | `ad1d113d6f663c9209d1ff175ebbcd47cfbdcc9537478b22fd8fd94de2657388` |
| `lean/SGDiam/R3/Conj.lean` (new in version 2) | 34 | `2fd5016af7bba87c3eafe5b7e63599588f7b8dc606e8809dd28f71060c16caf8` |
| `lean/SGDiam/Mono/Conn.lean` (new in version 2) | 148 | `5075c5b6d999c61a6e937724a578b0f5ed017661259bba28dfd22ffafb5ac8ae` |
| `lean/SGDiam/Mono/Upper.lean` (new in version 2) | 698 | `0af12c4df1c1f8db3bb5ee89cdd4540566d4dfc6ddef0e09b4fc26a9ce12e9ce` |
| `lean/SGDiam/Big.lean` | 41 | `e90f7de655d1e991398734a383d40d0287ee2ab5e2609251362151f0b29569e7` |
| `lean/SGDiam/Mono/R1.lean` (new in version 2) | 271 | `029074861995348a497116ab1ad0797b6d4d0f540ef9e060b7d91ef052070949` |
| `lean/SGDiam/Mono/Thm12.lean` (new in version 2) | 108 | `d4c1af7293a443bcd435d09d1de2cffc93d42fb3c4eb27ca417a2b81e6eade39` |
| `lean/SGDiam/Mono/Prop41.lean` (new in version 2) | 131 | `9a3a163b8419a906e2d3c9c73c1f3fbb49b520b877e766a09970691908d34247` |
| `lean/SGDiam/Main.lean` (changed in version 2) | 58 | `82b1d7613fa158198301ddb94617d9b2303c2304372e22d42d55c75de3cf65dd` |
| `lean/SGDiam/Mono/Cases.lean` (new in version 2) | 56 | `5865b8edae33914169fde029ba715d22af20f6707a05d0f575b52c4e3f7c8ae1` |
| `lean/SGDiam/Mono/Order.lean` (new in version 2) | 75 | `3ca818703e925afb1e92150d76c4381e5f1605c929fca7885b51e28a8607f694` |
| `lean/SGDiam/Mono/Four.lean` (new in version 2) | 211 | `7a6091461f0ed41ff1bfca64fcdcc012efb39532ddaa4f3b41713f3b2f7237d4` |
| `lean/SGDiam.lean` (changed in version 2) | 34 | `ae6bd847ef76a9bd389d2c1c706debbe89f444bc671374244987a9fc27b06cbe` |
| `lean/AxiomsCheck/SGDiamAxioms.lean` (changed in version 2) | 51 | `5972edbfedddbf9c0f2ae8371dae5a6772af1602f7d85f723e743b6800597826` |

## Build configuration

| File | SHA-256 |
|---|---|
| `lean/lakefile.toml` | `b6b1117074d94a1f28b9a45374f21bb3564b22b2bdfc7fb8ce3c7ece826b64ad` |
| `lean/lean-toolchain` | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` |
