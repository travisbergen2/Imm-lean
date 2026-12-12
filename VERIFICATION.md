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
| 31 | `IMM_Full_Model.lean` | `f44ff4b379b9ef15b3ed3fe7ed0e32c6a76980f0b17ae7a237461d8e4cf6b480` | Compiles clean. 23 theorems: 20 axiom-free, 1 on [propext], 2 on the standard three. Superseded in this repository on 2026-12-11 by the build below; this hash is the version in the published Zenodo deposit 10.5281/zenodo.25031591. |
| 32 | `IMM_InformationManifold_FoundationalSlice.lean` | `debf076b30aa99250e503e9b2568bc278746db94611935f7c51caace0ce75711` | Compiles clean. Self-printed audit, 10 theorems: 5 axiom-free, 5 on [propext]. |
| 33 | `IMM_Anchor_ComplexExponentiation_fixed.lean` | `9a26d34a5d30cc73f0dc4f05390da2c1e1958d42f24d25b8c029b4b5958a886a` | Compiles clean. 12 theorems, all on the standard three. |
| 34 | `IMM_Anchor_Tetration_fixed.lean` | `29e1a0ee3fb3b00962541188ef55d8e0c1ae4ff820cad21868803aea1bfe838e` | Compiles clean. 12 theorems, all on the standard three — including `reverseTower_eq_star_forwardTower` (conjugacy preservation). |
| 35 | `IMM_Consolidated.lean` | `c3d261ab0f48cd77dc6a93da71bd09406f14f3d3d085f80ba731eca1108bcc3d` | Compiles clean, no `sorry` warnings anywhere in the file. Self-printed audit covers 18 theorems (the foundational-slice and ObserverSpace sections): all axiom-free or [propext] only. The remaining sections are the same content as files 30, 33, 34, 36, audited standalone above. |
| 36 | `IMM_Anchor_Pentation_fixed.lean` | `7a2650ca7346fd7c83b31cd6aa9ac62f6637eb1ff1224525446a49c881d3bcc7` | Compiles clean. 12 theorems, all on the standard three — including `reversePentation_eq_star_forwardPentation`. |
| 37 | `SealedRoom.lean` | `47d94acdee1712c4c6b8cacfd7ab42a6fce16a07d32f8061267efb9d813f028b` | Compiles clean. Self-printed audit, 10 theorems: 8 axiom-free, 2 on [propext]. |

## December 11, 2026 additions

Six files checked on **2026-12-11** before upload, same environment as above
(Lean `v4.36.0-rc1`, Mathlib rev `ca997990d61c58157ec780f81e1c071a5f6e296b`).
Every file compiled with exit code 0, no errors, no `sorry` warnings, and no
audited theorem depends on `sorryAx` or any axiom beyond the standard three.
Axiom profiles are from identical copies with `#print axioms` lines appended
(originals unmodified). The new `IMM_Full_Model.lean` is a superset of the
December 9 build at the theorem-name level (no theorem names dropped) and
integrates the EdgeGrassmannian, StellaDeca, NumberlineCompression,
FiveStellaCompound, TetraOctaRecursion, and Bridges modules; the four
standalone module files below duplicate content inside it, so summed theorem
counts double-count those modules.

| File | SHA-256 | Verdict |
|------|---------|---------|
| `IMM_Full_Model.lean` (2026-12-11 build) | `bdb7e86dee624a65539eb321f90fdd03bbcd7ee079bc10d7e9b80ef218bcbfb8` | Compiles clean. 107 theorems: 31 axiom-free, 21 on [propext], 55 on the standard three. Superseded in this repository on 2026-12-12 by the build below; this hash is the version in the published Zenodo deposit 10.5281/zenodo.25108193. |
| `IMM_HyperoperationDecaStaircase.lean` | `f2c9e1bfca018541871ea6aeb9f78d425e9f40c2f7cc3d1138b4722c3a780e5e` | Compiles clean. 11 theorems: 4 on [propext], 2 on [propext, Quot.sound], 5 on the standard three. |
| `IMM_Edge_Hilbert_PositiveGrassmannian.lean` | `28eaff4d82f06513565fd1cf0a461e7f1d7edc4cdcade8dd26ec7663e41c289c` | Compiles clean. 32 theorems: 5 on [propext], 27 on the standard three. |
| `IMM_StellaDeca.lean` | `a8bcd7f37e6a6cf5004c56b27025afdda0bfcf66bd23781877b170a2de8701e1` | Compiles clean. 7 theorems: 2 axiom-free, 2 on [propext], 3 on the standard three. |
| `IMM_NumberlineCompression.lean` | `98f12908507889be158163fb4f6d82d2086fe379687f5b09651a7f5f09300971` | Compiles clean. 7 theorems, all on the standard three. |
| `IMM_TetraOctaRecursion.lean` | `410034d4af3b6a3dc3e0c766939f4834024ebcb0d3db12e851b336ac4a9e5f66` | Compiles clean. 15 theorems: 1 axiom-free, 7 on [propext], 7 on the standard three. |

## December 12, 2026 additions

Two files checked on **2026-12-12** before upload, same environment as above
(Lean `v4.36.0-rc1`, Mathlib rev `ca997990d61c58157ec780f81e1c071a5f6e296b`).
Every file compiled with exit code 0, no errors, no `sorry` warnings, and no
audited theorem depends on `sorryAx` or any axiom beyond the standard three.
Axiom profiles are from identical copies with `#print axioms` lines appended
(originals unmodified). The new `IMM_Full_Model.lean` is a superset of the
December 11 build at the theorem-name level (no theorem names dropped) and
adds the HoneycombAlternation module; the standalone Honeycomb file
duplicates content inside it, so summed theorem counts double-count it.

| File | SHA-256 | Verdict |
|------|---------|---------|
| `IMM_Full_Model.lean` (2026-12-12 build) | `a5d87ddcd566ca323f13c04db6eb4f87612734e091cd3e5496aa0bae0a5355aa` | Compiles clean. 127 theorems: 32 axiom-free, 24 on [propext], 5 on [propext, Quot.sound], 65 on the standard three. |
| `IMM_HoneycombAlternation.lean` | `985e69cb79ced502e4698e3a8ac51bb191a823a13ae8c0839d73e14d01704917` | Compiles clean. 20 theorems: 1 axiom-free, 3 on [propext], 5 on [propext, Quot.sound], 11 on the standard three. |

**Fence.** "Compiles clean" means the Lean kernel accepted every proof in
the file as written, under the environment above. It does not by itself
certify that a file's definitions capture an intended informal meaning —
each file states its own fence for that.
