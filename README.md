# IMM — Lean 4 Formalizations

Lean 4 formalizations of the **Information Manifold Model (IMM)**, by **Travis Bergen**
(ORCID [0009-0009-3950-8390](https://orcid.org/0009-0009-3950-8390)).
Part of the IMM series — concept DOI [10.5281/zenodo.19697792](https://doi.org/10.5281/zenodo.19697792).

These files are numbered as a series (28–37). Each file states its own fence:
what is proved, what is scaffold or definition, and what is not claimed.

## Files

| # | File | Contents | Imports |
|---|------|----------|---------|
| 28 | `Interpretation.lean` | "Each word is an assumption" — dictionaries, readings, belief sets, records | Core Lean |
| 29 | `ObserverSpace.lean` | Observer plurality; private internal states not recoverable from public output | Core Lean |
| 30 | `IMM_TemporalCore_ObserverSpace_companion.lean` | Temporal-core / observer-space scaffold; seven-way transition as model data | Mathlib |
| 31 | `IMM_Full_Model.lean` | Integrated model: information manifold, observer projection, trace/norm anchors, tetrahedron/octahedron observer geometry | Mathlib |
| 32 | `IMM_InformationManifold_FoundationalSlice.lean` | Foundational slice: Gaussian-integer arithmetic identities plus manifold/observer scaffolds | Mathlib |
| 33 | `IMM_Anchor_ComplexExponentiation_fixed.lean` | Anchor study: principal-branch complex exponentiation of the anchor pair 2 ± i | Mathlib |
| 34 | `IMM_Anchor_Tetration_fixed.lean` | Finite-height tetration over the principal-power convention; conjugacy preservation proved | Mathlib |
| 35 | `IMM_Consolidated.lean` | One-file merge of files 32, 30, 33, 34, 36, 29 (in that order) | Mathlib |
| 36 | `IMM_Anchor_Pentation_fixed.lean` | Pentation recurrence over the tetration convention, with an explicit height encoding | Mathlib |
| 37 | `SealedRoom.lean` | "The Difference Between Knowing and Being Told," run through Lean | Core Lean |

## Verification

Checked with Lean `v4.36.0-rc1`; the Mathlib files against Mathlib rev
`ca997990d61c58157ec780f81e1c071a5f6e296b`. Per-file results, including the
axiom profile of each file's theorems (`#print axioms`), are recorded in
[VERIFICATION.md](VERIFICATION.md). A file is listed there only with the
verdict its own check produced — no file is described as proved beyond what
its check shows.

## License

CC-BY-4.0. Free for people; organizations, contact the author.
