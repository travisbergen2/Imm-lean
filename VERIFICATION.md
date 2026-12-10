# Verification record

All ten files in this repository were checked on **2026-12-09** before upload.

- **Checker:** Lean `v4.36.0-rc1`.
- **Mathlib files** (30–36): checked against Mathlib rev
  `ca997990d61c58157ec780f81e1c071a5f6e296b`.
- **Core-Lean files** (28, 29, 37): checked without Mathlib.
- Every file compiled with exit code 0 and no errors. No file produced a
  `sorry` warning, and no audited theorem depends on `sorryAx` or on any
  axiom beyond the standard three (`propext`, `Classical.choice`,
  `Quot.sound`). Axiom profiles below are from `#print axioms` output —
  printed by the file itself where it carries an audit section, otherwise
  from an identical copy with `#print axioms` lines appended (the original
  files were not modified).

| # | File | SHA-256 | Verdict |
|---|------|---------|---------|
| 28 | `Interpretation.lean` | `9e79fd730097c8f6ec7f66db1ec831e2b37ea30cfb7a3897a8393555ab383974` | Compiles clean. 10 theorems: 5 axiom-free, 5 on [propext]. Byte-identical to the file verified 2026-12-04. |
| 29 | `ObserverSpace.lean` | `bfd9ef65239393bfd6d84474a35206f9cd222194531998c5cae2a5ffac9b65b4` | Compiles clean. 8 theorems, all axiom-free. Byte-identical to the file verified 2026-12-08. |
| 30 | `IMM_TemporalCore_ObserverSpace_companion.lean` | `3240b9aa7730702e1a22208719f3580eb10de7efaa2db2835b1e82fd2a5d7c44` | Compiles clean. 18 theorems: 8 axiom-free, 7 on [propext], 2 on [Quot.sound], 1 on the standard three. |
| 31 | `IMM_Full_Model.lean` | `f44ff4b379b9ef15b3ed3fe7ed0e32c6a76980f0b17ae7a237461d8e4cf6b480` | Compiles clean. 23 theorems: 20 axiom-free, 1 on [propext], 2 on the standard three. |
| 32 | `IMM_InformationManifold_FoundationalSlice.lean` | `debf076b30aa99250e503e9b2568bc278746db94611935f7c51caace0ce75711` | Compiles clean. Self-printed audit, 10 theorems: 5 axiom-free, 5 on [propext]. |
| 33 | `IMM_Anchor_ComplexExponentiation_fixed.lean` | `9a26d34a5d30cc73f0dc4f05390da2c1e1958d42f24d25b8c029b4b5958a886a` | Compiles clean. 12 theorems, all on the standard three. |
| 34 | `IMM_Anchor_Tetration_fixed.lean` | `29e1a0ee3fb3b00962541188ef55d8e0c1ae4ff820cad21868803aea1bfe838e` | Compiles clean. 12 theorems, all on the standard three — including `reverseTower_eq_star_forwardTower` (conjugacy preservation). |
| 35 | `IMM_Consolidated.lean` | `c3d261ab0f48cd77dc6a93da71bd09406f14f3d3d085f80ba731eca1108bcc3d` | Compiles clean, no `sorry` warnings anywhere in the file. Self-printed audit covers 18 theorems (the foundational-slice and ObserverSpace sections): all axiom-free or [propext] only. The remaining sections are the same content as files 30, 33, 34, 36, audited standalone above. |
| 36 | `IMM_Anchor_Pentation_fixed.lean` | `7a2650ca7346fd7c83b31cd6aa9ac62f6637eb1ff1224525446a49c881d3bcc7` | Compiles clean. 12 theorems, all on the standard three — including `reversePentation_eq_star_forwardPentation`. |
| 37 | `SealedRoom.lean` | `47d94acdee1712c4c6b8cacfd7ab42a6fce16a07d32f8061267efb9d813f028b` | Compiles clean. Self-printed audit, 10 theorems: 8 axiom-free, 2 on [propext]. |

**Fence.** "Compiles clean" means the Lean kernel accepted every proof in
the file as written, under the environment above. It does not by itself
certify that a file's definitions capture an intended informal meaning —
each file states its own fence for that.
