import Mathlib

/-!
# IMM Full Model — Foundational + Observer Geometry

This file integrates a formal scaffold for:
* IMM's information manifold and many-to-one observer projection;
* receiver primitives and epistemic claim labels;
* Gaussian/conjugate-pair arithmetic and the trace/norm anchors;
* the user's tetrahedron/octahedron/Stella observer-space construction;
* temporal core, operation faces, and seven candidate next-observer branches;
* observer scan / resolution windows and operation-level transitions.

The geometry-specific pieces are explicitly model definitions. They do not assert
that the proposed construction is an established physical law. The source PDFs
are represented at the formal level of their stated assumptions and claim status.

Integrated modules (appended after `end IMM`, each in its own namespace):
* `IMM.EdgeGrassmannian`   — Edge–Hilbert–Positive Grassmannian scaffold
  (originally `namespace IMM`; moved to a sub-namespace because its
  `ObserverProjection` clashes with the one above);
* `IMM.StellaDeca`         — four-Stella ring with deca connectors;
* `IMM.NumberlineCompression` — 3/2 scaling and the arctan window map;
* `IMM.FiveStellaCompound` — five Stellas in a dodecahedron (the ten-tetrahedron
  "deca"), checked on exact `a + b√5` coordinates;
* `IMM.TetraOctaRecursion` — 4 tetrahedra + 1 octahedron = a tetrahedron twice the size;
  the Stella as two polar-opposite tetrahedra sharing one core, swapped by a mirror
  (the 3D counterpart of conjugation); both recursion rules conserve volume;
* `IMM.HoneycombAlternation` — every face of the packing is a tetrahedron against a
  core (4 cores per tetrahedron, 8 tetrahedra per core), and the cube = one Stella
  plus 12 quarter-cores;
* `IMM.Bridges`            — theorems linking the modules to the core.
-/

namespace IMM

/-! ## I. Gaussian integer pair arithmetic -/

structure GaussianPair where
  re : ℤ
  im : ℤ
deriving DecidableEq, Repr

namespace GaussianPair

def conj (z : GaussianPair) : GaussianPair := ⟨z.re, -z.im⟩
def norm (z : GaussianPair) : ℤ := z.re * z.re + z.im * z.im
def trace (z : GaussianPair) : ℤ := 2 * z.re

instance : Add GaussianPair := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg GaussianPair := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub GaussianPair := ⟨fun a b => a + (-b)⟩
instance : Mul GaussianPair :=
  ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩

@[simp] theorem conj_re (z : GaussianPair) : (conj z).re = z.re := rfl
@[simp] theorem conj_im (z : GaussianPair) : (conj z).im = -z.im := rfl

def i : GaussianPair := ⟨0, 1⟩
def one : GaussianPair := ⟨1, 0⟩
def two : GaussianPair := ⟨2, 0⟩
def onePlusI : GaussianPair := ⟨1, 1⟩
def twoPlusI : GaussianPair := ⟨2, 1⟩
def anchor : GaussianPair := ⟨2, 2⟩

theorem i_mul_neg_i_eq_one : i * (-i) = one := by
  decide

theorem one_plus_one_eq_two : one + one = two := by
  decide

theorem onePlusI_add_conj_eq_two : onePlusI + conj onePlusI = two := by
  decide

theorem onePlusI_mul_conj_eq_two : onePlusI * conj onePlusI = two := by
  decide

theorem trace_onePlusI_eq_two : trace onePlusI = 2 := by
  decide

theorem norm_onePlusI_eq_two : norm onePlusI = 2 := by
  decide

theorem twoPlusI_add_conj_eq_four :
    twoPlusI + conj twoPlusI = ⟨4, 0⟩ := by
  decide

theorem trace_twoPlusI_eq_four : trace twoPlusI = 4 := by
  decide

theorem norm_twoPlusI_eq_five : norm twoPlusI = 5 := by
  decide

theorem twoPlusI_mul_conj_eq_five :
    twoPlusI * conj twoPlusI = ⟨5, 0⟩ := by
  decide

/-- A signed offset from the user's `(2,2)` anchor point. -/
def anchorTail (z : GaussianPair) : GaussianPair :=
  ⟨z.re - anchor.re, z.im - anchor.im⟩

def fromAnchorTail (d : GaussianPair) : GaussianPair :=
  ⟨d.re + anchor.re, d.im + anchor.im⟩

@[simp] theorem anchorTail_anchor : anchorTail anchor = ⟨0, 0⟩ := by
  decide

theorem reconstruct_from_anchorTail (z : GaussianPair) :
    fromAnchorTail (anchorTail z) = z := by
  cases z with
  | mk re im =>
    simp [fromAnchorTail, anchorTail, anchor]

end GaussianPair

/-! ## II. Controlled epistemic status vocabulary -/

inductive ClaimStatus
  | theoremGrade
  | derivedUnderAssumptions
  | identification
  | retrodiction
  | prediction
  | ansatz
  | conjecture
  | analogy
  | openProblem
  | externallyVerified
deriving DecidableEq, Repr

structure ClaimRecord where
  name : String
  status : ClaimStatus
  assumptions : List String
  statement : String
  caveat : String
deriving Repr

/-- Status labels are metadata: a label alone is not a proof object. -/
def statusLabel (s : ClaimStatus) : String :=
  match s with
  | .theoremGrade => "T"
  | .derivedUnderAssumptions => "D"
  | .identification => "I"
  | .retrodiction => "R"
  | .prediction => "P"
  | .ansatz => "A"
  | .conjecture => "Cj"
  | .analogy => "Analogy"
  | .openProblem => "Open"
  | .externallyVerified => "Ext"

/-! ## III. IMM information manifold and observer projection -/

/-- Abstract admissible informational configurations. -/
structure InformationManifold where
  State : Type
  [stateDecidableEq : DecidableEq State]

attribute [instance] InformationManifold.stateDecidableEq

/-- The observer-accessible output space. -/
structure ObservableSpace where
  Output : Type
  [outputDecidableEq : DecidableEq Output]

attribute [instance] ObservableSpace.outputDecidableEq

/-- A projection from complete states to observer-accessible outputs. -/
structure ObserverProjection (M : InformationManifold) (O : ObservableSpace) where
  project : M.State → O.Output

/-- Many-to-one: distinct states collapse to the same observer output. -/
def NonInjectiveProjection {M : InformationManifold} {O : ObservableSpace}
    (P : ObserverProjection M O) : Prop :=
  ∃ x y : M.State, x ≠ y ∧ P.project x = P.project y

/-- Boundedness is modeled as the existence of at least two distinguishable states
    while the observer output collapses them. -/
def ObserverBoundedness {M : InformationManifold} {O : ObservableSpace}
    (P : ObserverProjection M O) : Prop :=
  NonInjectiveProjection P

/-- The fiber over an output: all complete states compatible with that output. -/
def projectionFiber {M : InformationManifold} {O : ObservableSpace}
    (P : ObserverProjection M O) (o : O.Output) : Set M.State :=
  {x | P.project x = o}

/-- Determinate output is function-valued: every state maps to exactly one output. -/
theorem projection_has_single_output {M : InformationManifold} {O : ObservableSpace}
    (P : ObserverProjection M O) (x : M.State) :
    ∃! o : O.Output, P.project x = o := by
  refine ⟨P.project x, rfl, ?_⟩
  intro y h
  exact h.symm

/-! ## IV. Six canonical axiom slots (formalized as declarations) -/

structure IMMAxiomBundle (M : InformationManifold) (O : ObservableSpace) where
  A01_observerBounded : O.Output → Prop
  A02_projectionContinuous : Prop
  A03_fiberPositiveMeasure : Prop
  A04_spectralGapPositive : Prop
  A05_projectionEntropyNondecrease : Prop
  A06_homeostaticStableAttractor : Prop

/-- The six axiom descriptions from the consolidated core. The bundle itself does
    not claim consistency; the corpus records consistency as an open problem. -/
def canonicalAxiomNames : List String :=
  [ "A-01 Observer boundedness"
  , "A-02 Projection continuity and surjectivity"
  , "A-03 Nonempty positive-measure fibers"
  , "A-04 Positive spectral gap at the physical fixed point"
  , "A-05 Non-decreasing projection-entropy ordering"
  , "A-06 Homeostatic receiver stability"
  ]

def axiomConsistencyStatus : ClaimRecord :=
  { name := "Consistency of A-01 through A-06"
    status := .openProblem
    assumptions := canonicalAxiomNames
    statement := "The six axioms are jointly consistent."
    caveat := "Registered open problem Gap-CONS-1 in the consolidated corpus." }

/-! ## V. Receiver degrees of freedom -/

structure ReceiverPrimitives where
  temporalIntegration : ℝ
  signalGain : ℝ
  filteringThreshold : ℝ
  updateElasticity : ℝ
  ambiguityResolution : ℝ

structure EnvironmentParameters where
  entropy : ℝ
  pressure : ℝ

/-- The receiver/environment stability potential is left as a model-specified
    function; no particular potential is silently assumed. -/
abbrev StabilityPotential := ReceiverPrimitives → EnvironmentParameters → ℝ

def receiverPrimitiveNames : List String :=
  [ "TI — Temporal Integration"
  , "SG — Signal Gain"
  , "FT — Filtering Threshold"
  , "UE — Update Elasticity"
  , "AR — Ambiguity Resolution"
  ]

/-- AR selects an interpretation within an ambiguous fiber; UE controls update rate.
    These are separate coordinates by construction. -/
structure ReceiverAction where
  selectedFiberInterpretation : ℕ
  updateRate : ℝ

/-! ## VI. Observer scan, finite resolution, and observer spaces -/

structure ResolutionWindow where
  lower : ℝ
  upper : ℝ
  resolution : ℝ
  ordered : lower ≤ upper
  positiveResolution : 0 < resolution

def inWindow (w : ResolutionWindow) (x : ℝ) : Prop :=
  w.lower ≤ x ∧ x ≤ w.upper

structure ObserverScan (M : InformationManifold) (O : ObservableSpace) where
  projection : ObserverProjection M O
  window : ResolutionWindow
  render : O.Output → ℝ

/-- Different observers may produce different renderings of the same underlying
    state because their projections and render rules can differ. -/
def ObserverDisagreement {M : InformationManifold}
    (O₁ O₂ : ObservableSpace)
    (scan₁ : ObserverScan M O₁) (scan₂ : ObserverScan M O₂) : Prop :=
  ∃ x : M.State, scan₁.render (scan₁.projection.project x) ≠
                  scan₂.render (scan₂.projection.project x)

/-! ## VII. Tetrahedral edge values and conjugate pairing -/

def tetraEdgeValues : List GaussianPair :=
  [ ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨1, -1⟩, ⟨2, 1⟩, ⟨2, -1⟩ ]

def tetraTraceValues : List ℤ := tetraEdgeValues.map GaussianPair.trace
def tetraNormValues : List ℤ := tetraEdgeValues.map GaussianPair.norm

/-- The distinct trace values in the edge family described by the user. -/
def distinctTraceAnchors : List ℤ := [0, 2, 4]

/-- The distinct norm values in the edge family described by the user. -/
def distinctNormAnchors : List ℤ := [1, 2, 5]

theorem trace_values_are_user_sequence :
    tetraTraceValues = [0, 0, 2, 2, 4, 4] := by
  decide

theorem norm_values_are_user_sequence :
    tetraNormValues = [1, 1, 2, 2, 5, 5] := by
  decide

/-! ## VIII. Polyhedral observer-space construction (model layer) -/

inductive ObserverPerspective
  | externalBlue
  | internalGreen
deriving DecidableEq, Repr

inductive PolyhedralCell
  | tetrahedron
  | octahedron
  | stellaCore
  | stellaBlack
deriving DecidableEq, Repr

inductive FaceOperation
  | addition
  | multiplication
  | division
  | exponentiation
deriving DecidableEq, Repr

/-- The four faces carry the operations specified in the user's geometric frame. -/
def faceOperations : List FaceOperation :=
  [ .addition, .multiplication, .division, .exponentiation ]

/-- The exponentiation face is the temporal spike embedded in the core. -/
def temporalFace : FaceOperation := .exponentiation

structure PolyhedralObserverSpace where
  perspective : ObserverPerspective
  cell : PolyhedralCell
  faces : List FaceOperation
  containsTemporalCore : Bool
  candidateNextObserverSpaces : ℕ

def externalBlueObserverSpace : PolyhedralObserverSpace :=
  { perspective := .externalBlue
    cell := .tetrahedron
    faces := faceOperations
    containsTemporalCore := true
    candidateNextObserverSpaces := 0 }

def internalGreenObserverSpace : PolyhedralObserverSpace :=
  { perspective := .internalGreen
    cell := .tetrahedron
    faces := faceOperations
    containsTemporalCore := true
    candidateNextObserverSpaces := 7 }

/-- The black Stella layer encodes candidate next observer spaces but, in the
    user's frame, does not itself reflect on the temporal core. -/
def blackStellaLayer : PolyhedralObserverSpace :=
  { perspective := .externalBlue
    cell := .stellaBlack
    faces := faceOperations
    containsTemporalCore := false
    candidateNextObserverSpaces := 7 }

/-- A time-reflective core is modeled as consuming/containing the core and exposing
    seven candidate successor observer spaces. -/
def timeReflectiveStellaCore : PolyhedralObserverSpace :=
  { perspective := .internalGreen
    cell := .stellaCore
    faces := faceOperations
    containsTemporalCore := true
    candidateNextObserverSpaces := 7 }

theorem temporal_spike_is_exponentiation :
    temporalFace = .exponentiation := rfl

theorem internal_space_has_seven_candidates :
    internalGreenObserverSpace.candidateNextObserverSpaces = 7 := rfl

theorem time_reflective_core_has_seven_candidates :
    timeReflectiveStellaCore.candidateNextObserverSpaces = 7 := rfl

/-! ## IX. Octahedral recursion / scaling relation -/

/-- An octahedral child is described by a scale relation to its parent. Using
    rational scale keeps the half-scale condition exact. -/
structure OctahedronScaleRelation where
  parentScale : ℚ
  childScale : ℚ
  childCount : ℕ
  halfScale : childScale = parentScale / 2
  sixChildren : childCount = 6

def firstOctahedralGeneration : OctahedronScaleRelation :=
  { parentScale := 1
    childScale := 1 / 2
    childCount := 6
    halfScale := by norm_num
    sixChildren := rfl }

theorem octahedral_child_scale_is_half :
    firstOctahedralGeneration.childScale =
      firstOctahedralGeneration.parentScale / 2 := by
  exact firstOctahedralGeneration.halfScale

theorem octahedral_generation_has_six_children :
    firstOctahedralGeneration.childCount = 6 := by
  exact firstOctahedralGeneration.sixChildren

/-- Each octahedron is associated with eight tetrahedral sockets. -/
def tetraSocketCountPerOctahedron : ℕ := 8

theorem six_octahedra_eight_sockets_each :
    6 * tetraSocketCountPerOctahedron = 48 := by
  decide

/-! ## X. Operation hierarchy and transition scaffold -/

inductive OperationLevel
  | addition
  | multiplication
  | exponentiation
  | tetration
  | pentation
  | hexation
deriving DecidableEq, Repr

def operationRank : OperationLevel → ℕ
  | .addition => 0
  | .multiplication => 1
  | .exponentiation => 2
  | .tetration => 3
  | .pentation => 4
  | .hexation => 5

/-- A transition relation is intentionally a relation rather than a fixed rule:
    a future IMM derivation must specify its threshold/trigger. -/
def OperationTransition (src tgt : OperationLevel) : Prop :=
  operationRank src < operationRank tgt

/-- Transitions are decidable (they reduce to comparing natural-number ranks),
    so concrete transitions can be checked with `decide`. -/
instance : DecidableRel OperationTransition := fun a b =>
  inferInstanceAs (Decidable (operationRank a < operationRank b))

theorem addition_precedes_multiplication :
    OperationTransition .addition .multiplication := by
  decide

theorem multiplication_precedes_exponentiation :
    OperationTransition .multiplication .exponentiation := by
  decide

theorem exponentiation_precedes_hexation :
    OperationTransition .exponentiation .hexation := by
  decide

/-- Rendered quantity is a model output, not a claimed physical identity. -/
structure RenderedScalar where
  value : ℝ
  operationLevel : OperationLevel

abbrev RenderingRule := OperationLevel → GaussianPair → ℝ

def massRendering (rule : RenderingRule) (level : OperationLevel)
    (state : GaussianPair) : RenderedScalar :=
  { value := rule level state, operationLevel := level }

/-! ## XI. Claim ledger entries that preserve the corpus's epistemic distinctions -/

def arrowOfTimeClaim : ClaimRecord :=
  { name := "Structural arrow of time"
    status := .derivedUnderAssumptions
    assumptions := ["smooth state-space flow", "smooth surjective many-to-one projection",
                    "projection-entropy ordering"]
    statement := "Past fiber and projected future differ structurally."
    caveat := "The theorem strength is relative to the listed assumptions and regularity." }

def singleOutcomeClaim : ClaimRecord :=
  { name := "Single-outcome determinacy"
    status := .theoremGrade
    assumptions := ["projection is a function"]
    statement := "Each complete state maps to exactly one observer output."
    caveat := "Near-definitional; does not determine which outcome or solve the full measurement problem." }

def bornRuleBridgeClaim : ClaimRecord :=
  { name := "Born-rule bridge"
    status := .derivedUnderAssumptions
    assumptions := ["quadratic projection measure theorem", "Hilbert embeddability ansatz"]
    statement := "The standard Born rule follows under the Hilbert-embeddability bridge."
    caveat := "The bridge is an explicit ansatz, not silently treated as a theorem." }

def lorentzianClaim : ClaimRecord :=
  { name := "Lorentzian signature"
    status := .derivedUnderAssumptions
    assumptions := ["spectral coarse-graining dynamics"]
    statement := "Lorentzian signature is a stable attractor."
    caveat := "Stability is stated; uniqueness remains open in the consolidated core." }

/-- The Riemann Hypothesis exactly as Mathlib states it
(all nontrivial zeros of ζ have real part 1/2). IMM claims about RH refer to
this proposition, not to a paraphrase of it. -/
abbrev RHStatement : Prop := RiemannHypothesis

theorem RHStatement_eq_mathlib : RHStatement = RiemannHypothesis := rfl

/-- RH itself: proved outside the IMM corpus. -/
def riemannHypothesisExternalClaim : ClaimRecord :=
  { name := "Riemann Hypothesis (Mathlib `RiemannHypothesis`)"
    status := .externallyVerified
    assumptions := ["Lean 4 kernel", "Mathlib", "axioms propext, Classical.choice, Quot.sound"]
    statement := "All nontrivial zeros of the Riemann zeta function have real part 1/2."
    caveat := "Proof released 20 Nov 2026 by L. Alpöge (with Claude) as a Lean library; machine-checked by two independent kernels, not yet refereed. It is not imported into this file, so RHStatement is referenced here, not re-proved." }

/-- The IMM reframing of RH. Still open: RH being proved does not by itself
establish that it is a projection-equilibrium statement. -/
def riemannHypothesisClaim : ClaimRecord :=
  { name := "Riemann Hypothesis projection-equilibrium program"
    status := .openProblem
    assumptions := ["integer-prime projection", "spectral program", "RHStatement (externally verified)"]
    statement := "RH is reframed as a projection-equilibrium statement."
    caveat := "RH itself is now externally verified (see riemannHypothesisExternalClaim). What remains open is showing that the IMM projection-equilibrium formulation is equivalent to, or follows from, RHStatement." }

def scaleCorrespondenceClaim : ClaimRecord :=
  { name := "Cross-scale correspondence"
    status := .analogy
    assumptions := ["universality-class comparison"]
    statement := "Some systems may correspond dynamically at universality-class level."
    caveat := "Static structural isomorphism across scales was recorded as falsified." }

def geometryInterpretationClaim : ClaimRecord :=
  { name := "Polyhedral observer-space and temporal-core interpretation"
    status := .analogy
    assumptions := ["user-defined geometric mapping"]
    statement := "Tetrahedral perspectives, operation faces, temporal core, and seven successor options form a model layer."
    caveat := "The geometric interpretation is not asserted as established physical law." }

def claimLedger : List ClaimRecord :=
  [ arrowOfTimeClaim, singleOutcomeClaim, bornRuleBridgeClaim, lorentzianClaim,
    riemannHypothesisExternalClaim, riemannHypothesisClaim, scaleCorrespondenceClaim, geometryInterpretationClaim,
    axiomConsistencyStatus ]

/-! ## XII. Integration contract / open extension points -/

/-- Extension points intentionally remain abstract until their equations and proof
    dependencies are specified: entropy, spectral flow, Born deviation, gravity,
    cosmological predictions, RH positivity, and consciousness/phenomenology. -/
structure IMMExtensionPoints where
  projectionEntropy : ℝ → ℝ
  spectralFlow : ℝ → ℝ
  bornDeviation : ℝ → ℝ
  gravityRendering : ℝ → ℝ
  consciousnessProcess : ℝ → ℝ
  rhPositivityFunctional : ℝ → ℝ

/-- This marker records that the present file is a scaffold integrating definitions
    and selected elementary proofs, not a complete formalization of every corpus paper. -/
def formalizationScope : String :=
  "Core definitions + elementary Lean proofs + user polyhedral observer-space model; major analytic results remain extension points."

end IMM

-- ======================================================================
-- Module: Edge–Hilbert–Positive Grassmannian (IMM.EdgeGrassmannian)
-- ======================================================================

/-!
IMM Edge–Hilbert–Positive Grassmannian scaffold.

Formalizes Gaussian edge invariants, a conjugate-pair Hilbert vector,
and the 2×3 Plücker positivity predicate. It does not claim that the
full recursive Stella mesh satisfies positivity; that needs a concrete
incidence/matrix construction and proof.
-/

namespace IMM.EdgeGrassmannian

structure GaussianEdge where
  re : ℤ
  im : ℤ
  deriving DecidableEq, Repr

def conj (z : GaussianEdge) : GaussianEdge := ⟨z.re, -z.im⟩
def trace (z : GaussianEdge) : ℤ := 2 * z.re
def normSq (z : GaussianEdge) : ℤ := z.re ^ 2 + z.im ^ 2
def edgePair (z : GaussianEdge) : GaussianEdge × GaussianEdge := (z, conj z)
def invariantSignature (z : GaussianEdge) : ℤ × ℤ := (trace z, normSq z)

theorem trace_conj (z : GaussianEdge) : trace (conj z) = trace z := by
  simp [trace, conj]

theorem normSq_conj (z : GaussianEdge) : normSq (conj z) = normSq z := by
  simp [normSq, conj]

theorem normSq_nonnegative (z : GaussianEdge) : 0 ≤ normSq z := by
  simp [normSq]
  positivity

def anchor : GaussianEdge := ⟨1, 1⟩

theorem anchor_trace : trace anchor = 2 := by
  norm_num [trace, anchor]

theorem anchor_normSq : normSq anchor = 2 := by
  norm_num [normSq, anchor]

theorem anchor_signature : invariantSignature anchor = (2, 2) := by
  simp [invariantSignature, anchor_trace, anchor_normSq]

/-- The pair (z, conjugate z) as a vector in ℂ × ℂ. -/
def hilbertVector (z : GaussianEdge) : ℂ × ℂ :=
  (⟨z.re, z.im⟩, ⟨z.re, -z.im⟩)

/-- Squared norm in the standard product Hilbert space. -/
def pairNormSq (z : GaussianEdge) : ℝ :=
  Complex.normSq (⟨z.re, z.im⟩ : ℂ) +
  Complex.normSq (⟨z.re, -z.im⟩ : ℂ)

theorem pairNormSq_anchor : pairNormSq anchor = 4 := by
  norm_num [pairNormSq, anchor, Complex.normSq]

/-- The scalar squared norm is exactly the sum of the squared norms
of the two coordinates of `hilbertVector`. This connects the vector
representation to the previously defined norm functional. -/
theorem pairNormSq_eq_hilbertVector (z : GaussianEdge) :
    pairNormSq z =
      Complex.normSq (hilbertVector z).1 +
      Complex.normSq (hilbertVector z).2 := by
  rfl

/-- The conjugate-pair Hilbert squared norm is twice the Gaussian norm
squared. The integer norm is cast to the real scalar field. -/
theorem pairNormSq_eq_two_normSq (z : GaussianEdge) :
    pairNormSq z = 2 * (normSq z : ℝ) := by
  simp [pairNormSq, normSq, Complex.normSq]
  ring

/-- A 2×3 real matrix, entries row-wise. -/
structure Matrix2x3 where
  a₁₁ : ℝ
  a₁₂ : ℝ
  a₁₃ : ℝ
  a₂₁ : ℝ
  a₂₂ : ℝ
  a₂₃ : ℝ

def plucker12 (M : Matrix2x3) : ℝ := M.a₁₁ * M.a₂₂ - M.a₁₂ * M.a₂₁
def plucker13 (M : Matrix2x3) : ℝ := M.a₁₁ * M.a₂₃ - M.a₁₃ * M.a₂₁
def plucker23 (M : Matrix2x3) : ℝ := M.a₁₂ * M.a₂₃ - M.a₁₃ * M.a₂₂

def PluckerNonnegative (M : Matrix2x3) : Prop :=
  0 ≤ plucker12 M ∧ 0 ≤ plucker13 M ∧ 0 ≤ plucker23 M

/-- Columns (1,0), (0,1), (1,1): ordered minor Δ₂₃ is negative. -/
def mixedSignExample : Matrix2x3 := ⟨1, 0, 1, 0, 1, 1⟩

theorem mixedSignExample_plucker23 :
    plucker23 mixedSignExample = -1 := by
  norm_num [plucker23, mixedSignExample]

theorem mixedSignExample_not_nonnegative :
    ¬ PluckerNonnegative mixedSignExample := by
  intro h
  have h23 := h.2.2
  rw [mixedSignExample_plucker23] at h23
  norm_num at h23

/-- Columns (1,0), (1,1), (0,1): all ordered maximal minors are positive. -/
def positiveExample : Matrix2x3 := ⟨1, 1, 0, 0, 1, 1⟩

theorem positiveExample_plucker12 : plucker12 positiveExample = 1 := by
  norm_num [plucker12, positiveExample]

theorem positiveExample_plucker13 : plucker13 positiveExample = 1 := by
  norm_num [plucker13, positiveExample]

theorem positiveExample_plucker23 : plucker23 positiveExample = 1 := by
  norm_num [plucker23, positiveExample]

theorem positiveExample_nonnegative : PluckerNonnegative positiveExample := by
  rw [PluckerNonnegative, positiveExample_plucker12,
    positiveExample_plucker13, positiveExample_plucker23]
  norm_num

/--
A three-edge frame, using each Gaussian edge's real and imaginary parts
as the two coordinates of a column. This is the first explicit bridge
from Gaussian edge data into the 2×3 Plücker matrix.
-/
def edgeFrameMatrix (e₁ e₂ e₃ : GaussianEdge) : Matrix2x3 :=
  ⟨(e₁.re : ℝ), (e₂.re : ℝ), (e₃.re : ℝ),
   (e₁.im : ℝ), (e₂.im : ℝ), (e₃.im : ℝ)⟩

/-- Δ₁₂ is the oriented determinant of the first two edge columns. -/
theorem plucker12_edgeFrame (e₁ e₂ e₃ : GaussianEdge) :
    plucker12 (edgeFrameMatrix e₁ e₂ e₃) =
      (e₁.re : ℝ) * (e₂.im : ℝ) - (e₂.re : ℝ) * (e₁.im : ℝ) := by
  rfl

/-- Δ₁₃ is the oriented determinant of edge columns one and three. -/
theorem plucker13_edgeFrame (e₁ e₂ e₃ : GaussianEdge) :
    plucker13 (edgeFrameMatrix e₁ e₂ e₃) =
      (e₁.re : ℝ) * (e₃.im : ℝ) - (e₃.re : ℝ) * (e₁.im : ℝ) := by
  rfl

/-- Δ₂₃ is the oriented determinant of edge columns two and three. -/
theorem plucker23_edgeFrame (e₁ e₂ e₃ : GaussianEdge) :
    plucker23 (edgeFrameMatrix e₁ e₂ e₃) =
      (e₂.re : ℝ) * (e₃.im : ℝ) - (e₃.re : ℝ) * (e₂.im : ℝ) := by
  rfl

/-- Positivity for the edge frame is exactly nonnegativity of its
three oriented pairwise determinants. -/
theorem edgeFrame_plucker_nonnegative_iff
    (e₁ e₂ e₃ : GaussianEdge) :
    PluckerNonnegative (edgeFrameMatrix e₁ e₂ e₃) ↔
      0 ≤ (e₁.re : ℝ) * (e₂.im : ℝ) - (e₂.re : ℝ) * (e₁.im : ℝ) ∧
      0 ≤ (e₁.re : ℝ) * (e₃.im : ℝ) - (e₃.re : ℝ) * (e₁.im : ℝ) ∧
      0 ≤ (e₂.re : ℝ) * (e₃.im : ℝ) - (e₃.re : ℝ) * (e₂.im : ℝ) := by
  simp [PluckerNonnegative, plucker12_edgeFrame, plucker13_edgeFrame,
    plucker23_edgeFrame]

/-- A concrete edge frame matching the positive 2×3 example:
columns (1,0), (1,1), (0,1). -/
def positiveEdgeFrame : GaussianEdge × GaussianEdge × GaussianEdge :=
  (⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩)

theorem positiveEdgeFrame_plucker_nonnegative :
    PluckerNonnegative
      (edgeFrameMatrix positiveEdgeFrame.1 positiveEdgeFrame.2.1
        positiveEdgeFrame.2.2) := by
  norm_num [PluckerNonnegative, plucker12, plucker13, plucker23,
    edgeFrameMatrix, positiveEdgeFrame]

/-! ## Edge-frame minors as Gaussian products, and the conjugate-ordering obstruction -/

/-- A Gaussian edge read as a complex number. -/
def toComplex (z : GaussianEdge) : ℂ := ⟨z.re, z.im⟩

@[simp] theorem toComplex_re (z : GaussianEdge) : (toComplex z).re = z.re := rfl
@[simp] theorem toComplex_im (z : GaussianEdge) : (toComplex z).im = z.im := rfl

/-- The oriented determinant of two edge columns is the imaginary part of
`conj(e) * f`. Positive means `f` lies counterclockwise of `e` (by less than π). -/
theorem orientedDet_eq_im_conj_mul (e f : GaussianEdge) :
    (e.re : ℝ) * (f.im : ℝ) - (f.re : ℝ) * (e.im : ℝ) =
      (starRingEnd ℂ (toComplex e) * toComplex f).im := by
  simp [Complex.mul_im]
  ring

theorem plucker12_edgeFrame_eq_im (e₁ e₂ e₃ : GaussianEdge) :
    plucker12 (edgeFrameMatrix e₁ e₂ e₃) =
      (starRingEnd ℂ (toComplex e₁) * toComplex e₂).im := by
  rw [plucker12_edgeFrame, orientedDet_eq_im_conj_mul]

theorem plucker13_edgeFrame_eq_im (e₁ e₂ e₃ : GaussianEdge) :
    plucker13 (edgeFrameMatrix e₁ e₂ e₃) =
      (starRingEnd ℂ (toComplex e₁) * toComplex e₃).im := by
  rw [plucker13_edgeFrame, orientedDet_eq_im_conj_mul]

theorem plucker23_edgeFrame_eq_im (e₁ e₂ e₃ : GaussianEdge) :
    plucker23 (edgeFrameMatrix e₁ e₂ e₃) =
      (starRingEnd ℂ (toComplex e₂) * toComplex e₃).im := by
  rw [plucker23_edgeFrame, orientedDet_eq_im_conj_mul]

/-- An edge followed by its own conjugate has oriented determinant `-2·re·im`. -/
theorem orientedDet_self_conj (z : GaussianEdge) :
    (z.re : ℝ) * ((conj z).im : ℝ) - ((conj z).re : ℝ) * (z.im : ℝ) =
      -2 * (z.re : ℝ) * (z.im : ℝ) := by
  simp [conj]
  ring

/-- The conjugate followed by the edge has oriented determinant `+2·re·im`. -/
theorem orientedDet_conj_self (z : GaussianEdge) :
    ((conj z).re : ℝ) * (z.im : ℝ) - (z.re : ℝ) * ((conj z).im : ℝ) =
      2 * (z.re : ℝ) * (z.im : ℝ) := by
  simp [conj]
  ring

/-- Obstruction, columns 1–2: if `re·im > 0`, a frame with `z` then `conj z`
is never Plücker-nonnegative, whatever the third edge is. -/
theorem not_nonnegative_conj_pair_12 (z e : GaussianEdge)
    (h : 0 < z.re * z.im) :
    ¬ PluckerNonnegative (edgeFrameMatrix z (conj z) e) := by
  intro hP
  have h12 := hP.1
  rw [plucker12_edgeFrame, orientedDet_self_conj] at h12
  have hR : (0 : ℝ) < (z.re : ℝ) * (z.im : ℝ) := by exact_mod_cast h
  linarith

/-- Obstruction, columns 1–3. -/
theorem not_nonnegative_conj_pair_13 (z e : GaussianEdge)
    (h : 0 < z.re * z.im) :
    ¬ PluckerNonnegative (edgeFrameMatrix z e (conj z)) := by
  intro hP
  have h13 := hP.2.1
  rw [plucker13_edgeFrame, orientedDet_self_conj] at h13
  have hR : (0 : ℝ) < (z.re : ℝ) * (z.im : ℝ) := by exact_mod_cast h
  linarith

/-- Obstruction, columns 2–3. -/
theorem not_nonnegative_conj_pair_23 (z e : GaussianEdge)
    (h : 0 < z.re * z.im) :
    ¬ PluckerNonnegative (edgeFrameMatrix e z (conj z)) := by
  intro hP
  have h23 := hP.2.2
  rw [plucker23_edgeFrame, orientedDet_self_conj] at h23
  have hR : (0 : ℝ) < (z.re : ℝ) * (z.im : ℝ) := by exact_mod_cast h
  linarith

/-- Reversing the order (conjugate first) makes that minor positive. -/
theorem conj_first_minor_pos (z e : GaussianEdge) (h : 0 < z.re * z.im) :
    0 < plucker12 (edgeFrameMatrix (conj z) z e) := by
  rw [plucker12_edgeFrame, orientedDet_conj_self]
  have hR : (0 : ℝ) < (z.re : ℝ) * (z.im : ℝ) := by exact_mod_cast h
  linarith

/-- Concrete cases: the anchor `1 + i` and the edge `2 + i`, each followed by
its conjugate, cannot be in a nonnegative frame. -/
theorem anchor_conj_pair_not_nonnegative (e : GaussianEdge) :
    ¬ PluckerNonnegative (edgeFrameMatrix anchor (conj anchor) e) :=
  not_nonnegative_conj_pair_12 anchor e (by decide)

theorem twoPlusI_conj_pair_not_nonnegative (e : GaussianEdge) :
    ¬ PluckerNonnegative (edgeFrameMatrix ⟨2, 1⟩ (conj ⟨2, 1⟩) e) :=
  not_nonnegative_conj_pair_12 ⟨2, 1⟩ e (by decide)

/-- Observer map represented by a real matrix. -/
def ObserverProjection (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

def project {m n : ℕ} (Z : ObserverProjection m n)
    (v : Fin n → ℝ) : Fin m → ℝ :=
  fun i => ∑ j, Z i j * v j

/-- Image of a source set under the observer map. -/
def projectedSet {m n : ℕ} (Z : ObserverProjection m n)
    (S : Set (Fin n → ℝ)) : Set (Fin m → ℝ) :=
  project Z '' S

end IMM.EdgeGrassmannian

-- ======================================================================
-- Module: Stella–Deca ring (IMM.StellaDeca)
-- ======================================================================

namespace IMM.StellaDeca

/-- Four Stella structures are the nodes of the displayed ring. -/
abbrev StellaNode := Fin 4

/-- The four ring connectors, one for each adjacent node pair. -/
abbrev RingConnector := Fin 4

/-- A connector is a deca-star, not a Stella node. -/
structure DecaConnector where
  id : RingConnector
deriving DecidableEq, Repr

-- Connectors form a finite type (one per `Fin 4` index), so they can be counted.
deriving instance Fintype for DecaConnector

/-- The node at the beginning of connector i. -/
def sourceNode (c : DecaConnector) : StellaNode := c.id

/-- The node at the end of connector i, cyclically around the four-node ring. -/
def targetNode (c : DecaConnector) : StellaNode :=
  ⟨(c.id.val + 1) % 4, Nat.mod_lt _ (by decide)⟩

/-- Incidence: a deca connector is incident to either endpoint Stella. -/
def Incident (c : DecaConnector) (n : StellaNode) : Prop :=
  n = sourceNode c ∨ n = targetNode c

instance (c : DecaConnector) (n : StellaNode) : Decidable (Incident c n) :=
  inferInstanceAs (Decidable (n = sourceNode c ∨ n = targetNode c))

/-- Each deca contains five tetrahedral spikes indexed cyclically. -/
abbrev SpikeIndex := Fin 5

/-- Spike positions cycle counterclockwise by one step around the shared edge.
The index is the discrete five-position cycle; geometric realization is separate. -/
def nextSpike (k : SpikeIndex) : SpikeIndex :=
  ⟨(k.val + 1) % 5, Nat.mod_lt _ (by decide)⟩

/-- Five-step cyclicity of the spike-index successor. -/
theorem nextSpike_cycle (k : SpikeIndex) :
    (nextSpike (nextSpike (nextSpike (nextSpike (nextSpike k))))) = k := by
  fin_cases k <;> rfl

/-- The user's spike parameter condition: p is congruent to 1 modulo 4. -/
def SpikeParameterCondition (p : ℕ) : Prop :=
  p % 4 = 1

/-- The condition is inhabited by the canonical parameter p = 1. -/
theorem spike_parameter_one :
    SpikeParameterCondition 1 := by
  norm_num [SpikeParameterCondition]

/-- A general incidence record for a deca connector and its two Stella endpoints. -/
structure RingIncidence where
  connector : DecaConnector
  leftNode : StellaNode
  rightNode : StellaNode
  left_incident : leftNode = sourceNode connector
  right_incident : rightNode = targetNode connector

/-- Every ring connector has an incidence record determined by its endpoints. -/
def incidenceOf (c : DecaConnector) : RingIncidence :=
  ⟨c, sourceNode c, targetNode c, rfl, rfl⟩

/-- The model's combinatorial hierarchy: Stella nodes, deca connectors,
and five tetrahedral spike positions per deca. -/
structure RingModel where
  nodeCount : Nat := 4
  connectorCount : Nat := 4
  spikesPerDeca : Nat := 5

/-- The displayed ring: a `RingModel` built from the default counts. -/
def displayedRing : RingModel := {}

theorem displayed_ring_counts :
    displayedRing.nodeCount = 4 ∧
    displayedRing.connectorCount = 4 ∧
    displayedRing.spikesPerDeca = 5 :=
  ⟨rfl, rfl, rfl⟩

/-- The declared counts match the actual index types, so they are not just labels. -/
theorem displayed_ring_counts_match_types :
    displayedRing.nodeCount = Fintype.card StellaNode ∧
    displayedRing.connectorCount = Fintype.card DecaConnector ∧
    displayedRing.spikesPerDeca = Fintype.card SpikeIndex := by
  refine ⟨by simp [displayedRing], ?_, by simp [displayedRing]⟩
  rw [Fintype.card_congr ⟨DecaConnector.id, DecaConnector.mk, fun _ => rfl, fun _ => rfl⟩]
  simp [displayedRing]

/-- The ring closes: the last connector returns to the first node. -/
theorem ring_closes : targetNode ⟨3⟩ = (0 : StellaNode) := rfl

/-- Every Stella node is incident to exactly two connectors: the one leaving it
and the one arriving at it. -/
theorem node_incident_to_two (n : StellaNode) :
    (Finset.univ.filter (fun c : DecaConnector => Incident c n)).card = 2 := by
  fin_cases n <;> decide

/-- The spike count itself satisfies the spike parameter condition: 5 ≡ 1 (mod 4). -/
theorem spike_parameter_five :
    SpikeParameterCondition displayedRing.spikesPerDeca := by
  unfold SpikeParameterCondition displayedRing
  rfl

end IMM.StellaDeca

-- ======================================================================
-- Module: Numberline compression (IMM.NumberlineCompression)
-- ======================================================================

namespace IMM.NumberlineCompression

-- Real division and arctan are not computable, so the definitions are marked accordingly.
noncomputable section

structure GaussianPair where
  re : ℝ
  im : ℝ

def conjugate (z : GaussianPair) : GaussianPair := ⟨z.re, -z.im⟩

def normSq (z : GaussianPair) : ℝ := z.re ^ 2 + z.im ^ 2

theorem normSq_conjugate (z : GaussianPair) :
    normSq z = z.re ^ 2 + z.im ^ 2 := by
  rfl

def pairTwoOne : GaussianPair := ⟨2, 1⟩

/-- Conjugation preserves the squared norm. (The theorem above named
`normSq_conjugate` only unfolds `normSq`; this is the conjugate statement.) -/
theorem normSq_conjugate_eq (z : GaussianPair) :
    normSq (conjugate z) = normSq z := by
  simp [normSq, conjugate]

theorem pairTwoOne_normSq : normSq pairTwoOne = 5 := by
  norm_num [normSq, pairTwoOne]

def scaleThreeHalf (p : ℝ) : ℝ := p * (3 / 2)

def addHalf (p : ℝ) : ℝ := p + p / 2

theorem scaleThreeHalf_eq_addHalf (p : ℝ) :
    scaleThreeHalf p = addHalf p := by
  unfold scaleThreeHalf addHalf
  ring

theorem three_scale_value :
    scaleThreeHalf 3 = (9 / 2 : ℝ) ∧ addHalf 3 = (9 / 2 : ℝ) := by
  constructor <;> norm_num [scaleThreeHalf, addHalf]

def windowMap (x : ℝ) : ℝ :=
  2 + (4 / Real.pi) * Real.arctan x

theorem windowMap_zero : windowMap 0 = 2 := by
  norm_num [windowMap]

def WindowLower : ℝ := 0
def WindowUpper : ℝ := 4

/-- The window map sends the whole real line strictly inside the window (0, 4). -/
theorem windowMap_mem_window (x : ℝ) :
    WindowLower < windowMap x ∧ windowMap x < WindowUpper := by
  have hpi := Real.pi_pos
  have hc : (0 : ℝ) < 4 / Real.pi := by positivity
  have h1 := mul_lt_mul_of_pos_left (Real.neg_pi_div_two_lt_arctan x) hc
  have h2 := mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two x) hc
  have e1 : 4 / Real.pi * -(Real.pi / 2) = -2 := by field_simp; ring
  have e2 : 4 / Real.pi * (Real.pi / 2) = 2 := by field_simp; ring
  unfold windowMap WindowLower WindowUpper
  constructor <;> linarith

structure NumericalLayer where
  gaussianAnchor : GaussianPair := pairTwoOne
  anchorNorm : normSq gaussianAnchor = 5
  scaleRule : ∀ p : ℝ, scaleThreeHalf p = addHalf p
  windowCenter : windowMap 0 = 2

def numericalLayer : NumericalLayer :=
  ⟨pairTwoOne, pairTwoOne_normSq, scaleThreeHalf_eq_addHalf, windowMap_zero⟩

end

end IMM.NumberlineCompression

-- ======================================================================
-- Module: Five-Stella compound (IMM.FiveStellaCompound)
-- ======================================================================

/-!
# IMM Five-Stella Compound

Five Stellas (stella octangulae) sharing one centre, each inscribed in one of the
five cubes of a regular dodecahedron. Together they make ten regular tetrahedra
(the "deca") with five-fold symmetry.

Everything below is checked on exact coordinates. Numbers have the form
`a + b·√5` with integer `a, b` (type `Z5`), so no floating point is involved.
Coordinates are doubled (dodecahedron circumradius² = 12) to keep them integral;
octahedron-core points are stored as `u + v` (twice the edge midpoint).

Proved facts:
* 20 distinct dodecahedron vertices, all on one sphere;
* 30 dodecahedron edges, 12 pentagonal faces;
* each of the 5 cubes is a genuine cube (12 edges, 12 face diagonals, 4 body diagonals);
* each cube splits into two regular tetrahedra (a Stella) — 10 tetrahedra;
* every dodecahedron vertex is a corner of exactly 2 tetrahedra;
* the 60 tetrahedron edges are all distinct (no edge is shared);
* every pentagonal face carries a pentagram whose 5 lines come from 5 different Stellas;
* both tetrahedra of a Stella have the same octahedron core, a regular octahedron;
* the 30 core corners point exactly at the 30 dodecahedron edge midpoints, one each.

The physical / IMM interpretation of this compound is a model choice, not a theorem.
-/

namespace IMM.FiveStellaCompound

/-- Exact numbers `a + b·√5`. -/
structure Z5 where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr, Inhabited

instance : Add Z5 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg Z5 := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub Z5 := ⟨fun x y => x + -y⟩
instance : Mul Z5 := ⟨fun x y => ⟨x.a * y.a + 5 * x.b * y.b, x.a * y.b + x.b * y.a⟩⟩
instance : OfNat Z5 n := ⟨⟨n, 0⟩⟩

/-- The real number a `Z5` stands for. -/
noncomputable def Z5.toReal (x : Z5) : ℝ := x.a + x.b * Real.sqrt 5

theorem Z5.toReal_mul (x y : Z5) : (x * y).toReal = x.toReal * y.toReal := by
  have h : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  show ((x.a * y.a + 5 * x.b * y.b : ℤ) : ℝ) + ((x.a * y.b + x.b * y.a : ℤ) : ℝ) * Real.sqrt 5
      = (x.a + x.b * Real.sqrt 5) * (y.a + y.b * Real.sqrt 5)
  push_cast
  linear_combination (-(x.b * y.b : ℝ)) * h

theorem Z5.toReal_add (x y : Z5) : (x + y).toReal = x.toReal + y.toReal := by
  show ((x.a + y.a : ℤ) : ℝ) + ((x.b + y.b : ℤ) : ℝ) * Real.sqrt 5 = _
  unfold Z5.toReal; push_cast; ring

abbrev Vec3 := Z5 × Z5 × Z5

def vadd (u v : Vec3) : Vec3 := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
def vsub (u v : Vec3) : Vec3 := (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)
def vneg (u : Vec3) : Vec3 := (-u.1, -u.2.1, -u.2.2)
def dot (u v : Vec3) : Z5 := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2
def cross (u v : Vec3) : Vec3 :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1, u.2.2 * v.1 - u.1 * v.2.2, u.1 * v.2.1 - u.2.1 * v.1)
def sqDist (u v : Vec3) : Z5 := dot (vsub u v) (vsub u v)

/-- All unordered pairs from a list. -/
def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ pairs xs

/-- Cyclically adjacent pairs of a polygon. -/
def cycleEdges {α : Type} (l : List α) : List (α × α) :=
  match l with
  | [] => []
  | x :: _ => List.zip l (l.tail ++ [x])


def dodecaVertices : List Vec3 :=
  [ (⟨⟨-2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩⟩ : Vec3)
  , (⟨⟨-2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩⟩ : Vec3)
  , (⟨⟨-2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩⟩ : Vec3)
  , (⟨⟨-2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩⟩ : Vec3)
  , (⟨⟨2, 0⟩, ⟨-2, 0⟩, ⟨-2, 0⟩⟩ : Vec3)
  , (⟨⟨2, 0⟩, ⟨-2, 0⟩, ⟨2, 0⟩⟩ : Vec3)
  , (⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨-2, 0⟩⟩ : Vec3)
  , (⟨⟨2, 0⟩, ⟨2, 0⟩, ⟨2, 0⟩⟩ : Vec3)
  , (⟨⟨0, 0⟩, ⟨1, -1⟩, ⟨-1, -1⟩⟩ : Vec3)
  , (⟨⟨1, -1⟩, ⟨-1, -1⟩, ⟨0, 0⟩⟩ : Vec3)
  , (⟨⟨-1, -1⟩, ⟨0, 0⟩, ⟨1, -1⟩⟩ : Vec3)
  , (⟨⟨0, 0⟩, ⟨1, -1⟩, ⟨1, 1⟩⟩ : Vec3)
  , (⟨⟨1, -1⟩, ⟨1, 1⟩, ⟨0, 0⟩⟩ : Vec3)
  , (⟨⟨-1, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩⟩ : Vec3)
  , (⟨⟨0, 0⟩, ⟨-1, 1⟩, ⟨-1, -1⟩⟩ : Vec3)
  , (⟨⟨-1, 1⟩, ⟨-1, -1⟩, ⟨0, 0⟩⟩ : Vec3)
  , (⟨⟨1, 1⟩, ⟨0, 0⟩, ⟨1, -1⟩⟩ : Vec3)
  , (⟨⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, 1⟩⟩ : Vec3)
  , (⟨⟨-1, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩⟩ : Vec3)
  , (⟨⟨1, 1⟩, ⟨0, 0⟩, ⟨-1, 1⟩⟩ : Vec3) ]

def cubeIdx : List (List ℕ) :=
  [ [0, 1, 2, 3, 4, 5, 6, 7]
  , [2, 5, 8, 9, 13, 16, 17, 18]
  , [0, 7, 11, 12, 13, 14, 15, 16]
  , [3, 4, 9, 10, 11, 14, 18, 19]
  , [1, 6, 8, 10, 12, 15, 17, 19] ]

def tetraIdx : List (List ℕ) :=
  [ [0, 3, 5, 6]
  , [1, 2, 4, 7]
  , [2, 9, 16, 17]
  , [5, 8, 13, 18]
  , [0, 11, 12, 16]
  , [7, 13, 14, 15]
  , [3, 9, 14, 19]
  , [4, 10, 11, 18]
  , [1, 8, 12, 19]
  , [6, 10, 15, 17] ]

def faceIdx : List (List ℕ) :=
  [ [0, 8, 4, 15, 9]
  , [0, 8, 14, 2, 10]
  , [0, 9, 1, 13, 10]
  , [1, 9, 15, 5, 11]
  , [1, 11, 17, 3, 13]
  , [2, 10, 13, 3, 12]
  , [2, 12, 18, 6, 14]
  , [3, 12, 18, 7, 17]
  , [4, 8, 14, 6, 16]
  , [4, 15, 5, 19, 16]
  , [5, 11, 17, 7, 19]
  , [6, 16, 19, 7, 18] ]

def vtx (i : ℕ) : Vec3 := dodecaVertices.getD i default

/-- Squared lengths (doubled coordinates): dodecahedron edge `(2(√5−1))² = 24 − 8√5`,
cube edge 16, cube face diagonal = tetrahedron edge 32, cube body diagonal 48. -/
def dodecaEdgeSq : Z5 := ⟨24, -8⟩
def cubeEdgeSq : Z5 := 16
def tetraEdgeSq : Z5 := 32
def bodyDiagSq : Z5 := 48

def dodecaEdges : List (ℕ × ℕ) :=
  (pairs (List.range 20)).filter (fun p => sqDist (vtx p.1) (vtx p.2) = dodecaEdgeSq)

def countEq (l : List Z5) (x : Z5) : ℕ := (l.filter (· = x)).length

/-! ## The dodecahedron -/

theorem twenty_distinct_vertices :
    dodecaVertices.length = 20 ∧ dodecaVertices.Nodup := by decide

theorem vertices_on_one_sphere :
    dodecaVertices.all (fun v => dot v v = 12) = true := by decide

theorem thirty_edges : dodecaEdges.length = 30 := by decide

theorem twelve_pentagonal_faces :
    faceIdx.length = 12 ∧
    faceIdx.all (fun f => f.length = 5 ∧
      (cycleEdges f).all (fun e => sqDist (vtx e.1) (vtx e.2) = dodecaEdgeSq)) = true ∧
    (pairs faceIdx).all (fun p => !(p.1.all (· ∈ p.2))) = true := by decide

/-! ## Five cubes, five Stellas, ten tetrahedra -/

def isCube (c : List ℕ) : Bool :=
  let d := (pairs c).map (fun p => sqDist (vtx p.1) (vtx p.2))
  c.length == 8 && countEq d cubeEdgeSq == 12 && countEq d tetraEdgeSq == 12 &&
    countEq d bodyDiagSq == 4

theorem five_cubes : cubeIdx.length = 5 ∧ cubeIdx.all isCube = true := by decide

def isRegularTetra (t : List ℕ) : Bool :=
  t.length == 4 && (pairs t).all (fun p => sqDist (vtx p.1) (vtx p.2) = tetraEdgeSq)

theorem ten_regular_tetrahedra :
    tetraIdx.length = 10 ∧ tetraIdx.all isRegularTetra = true := by decide

/-- Tetrahedra `2k` and `2k+1` split cube `k` exactly in two: a Stella. -/
def stellaSplitsCube (k : ℕ) : Bool :=
  let c := cubeIdx.getD k []
  let t₁ := tetraIdx.getD (2 * k) []
  let t₂ := tetraIdx.getD (2 * k + 1) []
  t₁.all (· ∈ c) && t₂.all (· ∈ c) && t₁.all (· ∉ t₂)

theorem each_cube_holds_a_stella :
    (List.range 5).all stellaSplitsCube = true := by decide

theorem each_vertex_on_two_tetrahedra :
    (List.range 20).all (fun i => (tetraIdx.filter (i ∈ ·)).length == 2) = true := by
  decide

/-- No two of the ten tetrahedra share an edge. -/
theorem sixty_distinct_tetra_edges :
    (tetraIdx.flatMap pairs).length = 60 ∧ (tetraIdx.flatMap pairs).Nodup := by decide

/-! ## A five-point star on every face, one line from each Stella -/

def cubeOf (p : ℕ × ℕ) : ℕ :=
  (List.range 5).findIdx (fun k => p.1 ∈ cubeIdx.getD k [] && p.2 ∈ cubeIdx.getD k [])

def faceDiagonals (f : List ℕ) : List (ℕ × ℕ) :=
  (pairs f).filter (fun p => sqDist (vtx p.1) (vtx p.2) ≠ dodecaEdgeSq)

theorem every_face_pentagram_from_five_stellas :
    faceIdx.all (fun f =>
      (faceDiagonals f).length == 5 &&
      (faceDiagonals f).all (fun p => sqDist (vtx p.1) (vtx p.2) = cubeEdgeSq) &&
      ((faceDiagonals f).map cubeOf).Nodup && ((faceDiagonals f).map cubeOf).all (· < 5))
      = true := by decide

/-! ## The octahedron cores -/

/-- Core points of Stella `k` from tetrahedron `j`: the six edge midpoints (doubled). -/
def corePts (j : ℕ) : List Vec3 :=
  (pairs (tetraIdx.getD j [])).map (fun p => vadd (vtx p.1) (vtx p.2))

/-- Both tetrahedra of a Stella have the same core, and it is a centred regular
octahedron: six distinct points, each opposite point present, all non-opposite
pairs at one common distance. -/
def isStellaCore (k : ℕ) : Bool :=
  let P := corePts (2 * k)
  let Q := corePts (2 * k + 1)
  let d := (pairs P).filter (fun p => p.2 ≠ vneg p.1) |>.map (fun p => sqDist p.1 p.2)
  P.length == 6 && P.Nodup && P.all (· ∈ Q) && Q.all (· ∈ P) &&
    P.all (fun p => vneg p ∈ P) && d.length == 12 && d.all (· = d.headD 0)

theorem five_regular_octahedron_cores :
    (List.range 5).all isStellaCore = true := by decide

def allCorePts : List Vec3 := (List.range 5).flatMap (fun k => corePts (2 * k))

def edgeMid (e : ℕ × ℕ) : Vec3 := vadd (vtx e.1) (vtx e.2)

/-- The dodecahedron edge whose midpoint direction a core point matches
(parallel, same side: cross product zero and dot product exactly `8 + 8√5`). -/
def matchedEdge (p : Vec3) : ℕ :=
  dodecaEdges.findIdx (fun e => cross p (edgeMid e) = (0, 0, 0) && dot p (edgeMid e) = ⟨8, 8⟩)

theorem cores_point_at_edge_midpoints :
    allCorePts.length = 30 ∧ allCorePts.Nodup ∧
    (allCorePts.map matchedEdge).all (· < 30) = true ∧
    (allCorePts.map matchedEdge).Nodup := by decide

/-- `8 + 8√5` is positive, so "same side" really means the same direction. -/
theorem match_dot_positive : 0 < (⟨8, 8⟩ : Z5).toReal := by
  unfold Z5.toReal; positivity

end IMM.FiveStellaCompound

-- ======================================================================
-- Module: Tetra–octa recursion and the conjugate Stella (IMM.TetraOctaRecursion)
-- ======================================================================

/-!
# IMM Tetra–Octa Recursion and the Conjugate Stella

Exact integer coordinates (all doubled so midpoints stay integral):
* big tetrahedron A: cube corners with an even number of minus signs, scaled by 2;
* big tetrahedron B: the odd ones (A's polar opposite);
* octahedron core: (±2,0,0), (0,±2,0), (0,0,±2).

Proved:
* A and B have the same octahedron core: the 6 edge midpoints of A are exactly
  the core's 6 vertices, and the same holds for B;
* A = its 4 corner tetrahedra + the core: each corner piece is a regular
  tetrahedron at half scale, and the volumes add up exactly (64 + 64 = 128);
* the mirror z ↦ −z swaps A and B, fixes the core, and is an involution — the 3D
  counterpart of conjugation swapping 1 + i and 1 − i (also an involution);
* both recursion rules conserve volume: tetra → 4 tetra + 1 octa and
  octa → 6 octa + 8 tetra, each at half scale (volume ÷ 8).

The IMM reading of this (observer pair, temporal core) is a model choice, not a theorem.
-/

namespace IMM.TetraOctaRecursion

abbrev V3 := ℤ × ℤ × ℤ

def add (u v : V3) : V3 := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
def sub (u v : V3) : V3 := (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)
def dist2 (u v : V3) : ℤ := let d := sub u v; d.1 ^ 2 + d.2.1 ^ 2 + d.2.2 ^ 2
/-- Midpoint; every pair used below has even coordinate sums. -/
def mid (u v : V3) : V3 := ((u.1 + v.1) / 2, (u.2.1 + v.2.1) / 2, (u.2.2 + v.2.2) / 2)
/-- Six times the volume of tetrahedron abcd (absolute determinant). -/
def sixVol (a b c d : V3) : ℤ :=
  let x := sub b a; let y := sub c a; let z := sub d a
  |x.1 * (y.2.1 * z.2.2 - y.2.2 * z.2.1) - x.2.1 * (y.1 * z.2.2 - y.2.2 * z.1)
    + x.2.2 * (y.1 * z.2.1 - y.2.1 * z.1)|

def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ pairs xs

def sameSet (l m : List V3) : Bool := l.all (· ∈ m) && m.all (· ∈ l) && l.length == m.length

def tetraA : List V3 := [(2, 2, 2), (2, -2, -2), (-2, 2, -2), (-2, -2, 2)]
def tetraB : List V3 := [(-2, -2, -2), (-2, 2, 2), (2, -2, 2), (2, 2, -2)]
def core : List V3 := [(2, 0, 0), (-2, 0, 0), (0, 2, 0), (0, -2, 0), (0, 0, 2), (0, 0, -2)]

def edgeMids (t : List V3) : List V3 := (pairs t).map (fun p => mid p.1 p.2)

/-! ## One shared core -/

theorem A_and_B_are_regular :
    (pairs tetraA).all (fun p => dist2 p.1 p.2 = 32) = true ∧
    (pairs tetraB).all (fun p => dist2 p.1 p.2 = 32) = true := by decide

theorem core_is_edge_midpoints_of_A : sameSet (edgeMids tetraA) core = true := by decide
theorem core_is_edge_midpoints_of_B : sameSet (edgeMids tetraB) core = true := by decide

theorem core_is_regular_octahedron :
    (pairs core).all (fun p => dist2 p.1 p.2 = 8 || dist2 p.1 p.2 = 16) = true ∧
    ((pairs core).filter (fun p => dist2 p.1 p.2 = 8)).length = 12 := by decide

/-! ## A = 4 corner tetrahedra + the core -/

/-- The corner tetrahedron of `t` at its vertex `v`: `v` and the midpoints of its three edges. -/
def corner (t : List V3) (v : V3) : List V3 := v :: (t.filter (· ≠ v)).map (mid v)

theorem corners_of_A_are_half_scale_regular :
    tetraA.all (fun v => (pairs (corner tetraA v)).all (fun p => dist2 p.1 p.2 = 8)) = true := by
  decide

theorem corners_of_A_sit_on_the_core :
    tetraA.all (fun v => (corner tetraA v).tail.all (· ∈ core)) = true := by decide

def sixVolList (l : List V3) : ℤ := sixVol (l.getD 0 default) (l.getD 1 default)
  (l.getD 2 default) (l.getD 3 default)

/-- The core cut into four pieces around its vertical axis. -/
def corePieces : List (List V3) :=
  [[(0,0,2),(0,0,-2),(2,0,0),(0,2,0)], [(0,0,2),(0,0,-2),(0,2,0),(-2,0,0)],
   [(0,0,2),(0,0,-2),(-2,0,0),(0,-2,0)], [(0,0,2),(0,0,-2),(0,-2,0),(2,0,0)]]

theorem volumes_add_up :
    sixVolList tetraA = 128 ∧
    tetraA.all (fun v => sixVolList (corner tetraA v) = 16) = true ∧
    (corePieces.map sixVolList).sum = 64 ∧
    4 * 16 + 64 = 128 := by decide

/-! ## The mirror is the 3D conjugation -/

def mirror (u : V3) : V3 := (u.1, u.2.1, -u.2.2)

theorem mirror_involution (u : V3) : mirror (mirror u) = u := by
  simp [mirror]

theorem mirror_swaps_A_and_B :
    sameSet (tetraA.map mirror) tetraB = true ∧ sameSet (tetraB.map mirror) tetraA = true := by
  decide

theorem mirror_fixes_core : sameSet (core.map mirror) core = true := by decide

/-- Conjugation on Gaussian pairs, written the same way: negate one coordinate. -/
def conjPair (z : ℤ × ℤ) : ℤ × ℤ := (z.1, -z.2)

theorem conj_involution (z : ℤ × ℤ) : conjPair (conjPair z) = z := by simp [conjPair]

theorem conj_swaps_one_plus_i : conjPair (1, 1) = (1, -1) ∧ conjPair (1, -1) = (1, 1) := by
  decide

/-- Both maps fix exactly what they "share": conjugation fixes the real axis, the
mirror fixes the plane z = 0, which contains four of the core's six vertices. -/
theorem fixed_sets :
    (∀ a : ℤ, conjPair (a, 0) = (a, 0)) ∧
    (core.filter (fun v => mirror v = v)).length = 4 := by
  refine ⟨fun a => by simp [conjPair], by decide⟩

/-! ## Both recursion rules conserve volume (half scale = volume ÷ 8) -/

/-- With `t` the volume of a tetrahedron, an octahedron of the same edge is `4 t`. -/
theorem tetra_rule_conserves_volume (t : ℚ) : 4 * (t / 8) + (4 * t) / 8 = t := by ring

theorem octa_rule_conserves_volume (t : ℚ) : 6 * ((4 * t) / 8) + 8 * (t / 8) = 4 * t := by
  ring

end IMM.TetraOctaRecursion

-- ======================================================================
-- Module: Honeycomb alternation and the cube decomposition (IMM.HoneycombAlternation)
-- ======================================================================

/-!
# IMM Honeycomb Alternation and the Cube Decomposition

Integer lattice model of the tetra–core packing (edge length √2):
* lattice points with an even coordinate sum are the corners;
* a core (octahedron) sits at every point `c` with an odd coordinate sum, with
  corners `c ± e₁, c ± e₂, c ± e₃`;
* tetrahedra come in two mirror orientations at every even point `v`:
  `upTet v = {v, v+(1,1,0), v+(1,0,1), v+(0,1,1)}` and `downTet v` (minus signs).

Proved, for every cell anywhere in the packing (not just one sample):
* each of a tetrahedron's 4 faces is a face of a core, and the core lies on the
  opposite side of that face — so every tetrahedron is wrapped by exactly 4 cores;
* each of a core's 8 faces is a face of a regular tetrahedron of the packing, on
  the opposite side — so every core is wrapped by exactly 8 tetrahedra;
* hence every face is a tetrahedron-against-core contact.

Cube decomposition (cube [0,2]³): one Stella (the core at the centre plus its 8
spikes, whose tips are the 8 cube corners) and 12 cores centred on the 12 cube
edges, a quarter of each inside the cube. Volumes: 8 + 4 + 12 = 24 tetrahedron-units
= the cube's volume 8.

Scope: that these cells fill space without overlap is the known structure of the
packing; here it is checked through the face-by-face contacts and the volume count,
not proved as a full tiling theorem. The IMM reading is a model choice.
-/

namespace IMM.HoneycombAlternation

@[ext] structure V3 where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq, Repr

def add (a b : V3) : V3 := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩
def sub (a b : V3) : V3 := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩

def det3 (a b c : V3) : ℤ :=
  a.x * (b.y * c.z - b.z * c.y) - a.y * (b.x * c.z - b.z * c.x) + a.z * (b.x * c.y - b.y * c.x)

/-- Which side of the plane through `a b c` the point `p` is on (sign), times 6·volume. -/
def orient (a b c p : V3) : ℤ := det3 (sub b a) (sub c a) (sub p a)

def dist2 (a b : V3) : ℤ := (a.x - b.x) ^ 2 + (a.y - b.y) ^ 2 + (a.z - b.z) ^ 2

def EvenPt (v : V3) : Prop := (v.x + v.y + v.z) % 2 = 0
def OddPt (v : V3) : Prop := (v.x + v.y + v.z) % 2 = 1

instance : DecidablePred EvenPt := fun v => inferInstanceAs (Decidable ((v.x + v.y + v.z) % 2 = 0))
instance : DecidablePred OddPt := fun v => inferInstanceAs (Decidable ((v.x + v.y + v.z) % 2 = 1))

/-! ## Cells -/

def octa (c : V3) : List V3 :=
  [add c ⟨1,0,0⟩, sub c ⟨1,0,0⟩, add c ⟨0,1,0⟩, sub c ⟨0,1,0⟩, add c ⟨0,0,1⟩, sub c ⟨0,0,1⟩]

def upTet (v : V3) : List V3 := [v, add v ⟨1,1,0⟩, add v ⟨1,0,1⟩, add v ⟨0,1,1⟩]
def downTet (v : V3) : List V3 := [v, sub v ⟨1,1,0⟩, sub v ⟨1,0,1⟩, sub v ⟨0,1,1⟩]

/-! ## Every tetrahedron is wrapped by 4 cores -/

/-- Face `i` of a tetrahedron = all corners except corner `i`. -/
def face (t : List V3) (i : ℕ) : List V3 := (t.eraseIdx i)

def upCenters (v : V3) : List V3 :=
  [add v ⟨1,1,1⟩, add v ⟨0,0,1⟩, add v ⟨0,1,0⟩, add v ⟨1,0,0⟩]
def downCenters (v : V3) : List V3 :=
  [sub v ⟨1,1,1⟩, sub v ⟨0,0,1⟩, sub v ⟨0,1,0⟩, sub v ⟨1,0,0⟩]

theorem upTet_regular (v : V3) :
    ∀ a ∈ upTet v, ∀ b ∈ upTet v, a ≠ b → dist2 a b = 2 := by
  simp only [upTet, add, List.mem_cons, List.mem_nil_iff, or_false]
  rintro a (rfl|rfl|rfl|rfl) b (rfl|rfl|rfl|rfl) h <;>
    first | exact absurd rfl h | (simp only [dist2]; ring)

theorem downTet_regular (v : V3) :
    ∀ a ∈ downTet v, ∀ b ∈ downTet v, a ≠ b → dist2 a b = 2 := by
  simp only [downTet, sub, List.mem_cons, List.mem_nil_iff, or_false]
  rintro a (rfl|rfl|rfl|rfl) b (rfl|rfl|rfl|rfl) h <;>
    first | exact absurd rfl h | (simp only [dist2]; ring)

/-- The core behind each face of an up-tetrahedron has odd centre (it is a core of
the packing) whenever the tetrahedron's corner `v` is even. -/
theorem upCenters_are_cores (v : V3) (hv : EvenPt v) :
    ∀ c ∈ upCenters v, OddPt c := by
  unfold EvenPt at hv
  simp only [upCenters, add, List.mem_cons, List.mem_nil_iff, or_false]
  rintro c (rfl|rfl|rfl|rfl) <;> simp only [OddPt] <;> omega

theorem downCenters_are_cores (v : V3) (hv : EvenPt v) :
    ∀ c ∈ downCenters v, OddPt c := by
  unfold EvenPt at hv
  simp only [downCenters, sub, List.mem_cons, List.mem_nil_iff, or_false]
  rintro c (rfl|rfl|rfl|rfl) <;> simp only [OddPt] <;> omega

/-- Each face of an up-tetrahedron is a face of the core behind it. -/
theorem upTet_faces_on_cores (v : V3) :
    ∀ i < 4, ∀ p ∈ face (upTet v) i, p ∈ octa ((upCenters v).getD i v) := by
  intro i hi
  interval_cases i <;> simp [face, upTet, upCenters, octa, add, sub]

theorem downTet_faces_on_cores (v : V3) :
    ∀ i < 4, ∀ p ∈ face (downTet v) i, p ∈ octa ((downCenters v).getD i v) := by
  intro i hi
  interval_cases i <;> simp [face, downTet, downCenters, octa, add, sub]

/-- The core and the tetrahedron are on opposite sides of their shared face:
the omitted corner and the core centre get opposite orientation signs. -/
theorem upTet_core_opposite_side (v : V3) :
    ∀ i < 4,
      let f := face (upTet v) i
      orient (f.getD 0 v) (f.getD 1 v) (f.getD 2 v) ((upTet v).getD i v) *
      orient (f.getD 0 v) (f.getD 1 v) (f.getD 2 v) ((upCenters v).getD i v) < 0 := by
  intro i hi
  interval_cases i <;>
    simp only [face, upTet, upCenters, add, sub, orient, det3, List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] <;>
    ring_nf <;> norm_num

theorem downTet_core_opposite_side (v : V3) :
    ∀ i < 4,
      let f := face (downTet v) i
      orient (f.getD 0 v) (f.getD 1 v) (f.getD 2 v) ((downTet v).getD i v) *
      orient (f.getD 0 v) (f.getD 1 v) (f.getD 2 v) ((downCenters v).getD i v) < 0 := by
  intro i hi
  interval_cases i <;>
    simp only [face, downTet, downCenters, sub, orient, det3, List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] <;>
    ring_nf <;> norm_num

/-- The four cores around a tetrahedron are four different cores. -/
theorem four_distinct_cores (v : V3) :
    (upCenters v).Nodup ∧ (downCenters v).Nodup := by
  constructor <;> simp [upCenters, downCenters, add, sub]

/-! ## Every core is wrapped by 8 tetrahedra -/

def sgn : Bool → ℤ
  | true => 1
  | false => -1

/-- Face of core `c` picked by a sign choice on each axis. -/
def octaFace (c : V3) (s : Bool × Bool × Bool) : List V3 :=
  [add c ⟨sgn s.1, 0, 0⟩, add c ⟨0, sgn s.2.1, 0⟩, add c ⟨0, 0, sgn s.2.2⟩]

/-- The tetrahedron on that face: the face plus the tip `c + (±1, ±1, ±1)`. -/
def apex (c : V3) (s : Bool × Bool × Bool) : V3 := add c ⟨sgn s.1, sgn s.2.1, sgn s.2.2⟩

theorem octaFace_is_core_face (c : V3) (s : Bool × Bool × Bool) :
    ∀ p ∈ octaFace c s, p ∈ octa c := by
  obtain ⟨a, b, d⟩ := s
  cases a <;> cases b <;> cases d <;> simp [octaFace, octa, sgn, add, sub] <;> omega

/-- The tetrahedron on each core face is regular with the packing's edge length. -/
theorem core_face_tet_regular (c : V3) (s : Bool × Bool × Bool) :
    ∀ a ∈ apex c s :: octaFace c s, ∀ b ∈ apex c s :: octaFace c s, a ≠ b → dist2 a b = 2 := by
  obtain ⟨a', b', d'⟩ := s
  cases a' <;> cases b' <;> cases d' <;>
  · simp only [apex, octaFace, sgn, add, List.mem_cons, List.mem_nil_iff, or_false, sgn.eq_1, sgn.eq_2]
    rintro a (rfl|rfl|rfl|rfl) b (rfl|rfl|rfl|rfl) h <;>
      first | exact absurd rfl h | (simp only [dist2]; ring)

/-- …and it lies on the far side of the face from the core. -/
theorem core_face_tet_opposite_side (c : V3) (s : Bool × Bool × Bool) :
    let f := octaFace c s
    orient (f.getD 0 c) (f.getD 1 c) (f.getD 2 c) (apex c s) *
    orient (f.getD 0 c) (f.getD 1 c) (f.getD 2 c) c < 0 := by
  obtain ⟨a, b, d⟩ := s
  cases a <;> cases b <;> cases d <;>
    simp only [octaFace, apex, sgn, add, sub, orient, det3, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, sgn.eq_1, sgn.eq_2] <;> ring_nf <;> norm_num

/-- The tip of each of those tetrahedra is an even corner of the packing when the
core is a core (odd centre). -/
theorem core_face_tet_tip_even (c : V3) (hc : OddPt c) (s : Bool × Bool × Bool) :
    EvenPt (apex c s) := by
  unfold OddPt at hc
  obtain ⟨a, b, d⟩ := s
  cases a <;> cases b <;> cases d <;> simp [EvenPt, apex, sgn, add] <;> omega

def allSigns : List (Bool × Bool × Bool) :=
  [(true,true,true),(true,true,false),(true,false,true),(true,false,false),
   (false,true,true),(false,true,false),(false,false,true),(false,false,false)]

/-- Eight different tetrahedra around every core. -/
theorem eight_distinct_tets (c : V3) : (allSigns.map (apex c)).Nodup := by
  simp [allSigns, apex, sgn, add]

/-! ## The cube [0,2]³ = one Stella + 12 quarter-cores -/

def stellaCore : V3 := ⟨1, 1, 1⟩

def cubeCorners : List V3 :=
  [⟨0,0,0⟩,⟨2,0,0⟩,⟨0,2,0⟩,⟨0,0,2⟩,⟨2,2,0⟩,⟨2,0,2⟩,⟨0,2,2⟩,⟨2,2,2⟩]

def inCube (p : V3) : Bool := 0 ≤ p.x && p.x ≤ 2 && 0 ≤ p.y && p.y ≤ 2 && 0 ≤ p.z && p.z ≤ 2

/-- The Stella's 8 spike tips are exactly the 8 corners of the cube. -/
theorem stella_tips_are_cube_corners :
    (allSigns.map (apex stellaCore)).all (· ∈ cubeCorners) = true ∧
    cubeCorners.all (· ∈ allSigns.map (apex stellaCore)) = true := by decide

/-- The whole Stella (core plus all 8 spikes) sits inside the cube. -/
theorem stella_inside_cube :
    (octa stellaCore).all inCube = true ∧
    allSigns.all (fun s => (apex stellaCore s :: octaFace stellaCore s).all inCube) = true := by
  decide

/-- The 12 edge cores: centred on the midpoints of the cube's 12 edges. -/
def edgeCores : List V3 :=
  [⟨1,0,0⟩,⟨1,2,0⟩,⟨1,0,2⟩,⟨1,2,2⟩, ⟨0,1,0⟩,⟨2,1,0⟩,⟨0,1,2⟩,⟨2,1,2⟩,
   ⟨0,0,1⟩,⟨2,0,1⟩,⟨0,2,1⟩,⟨2,2,1⟩]

def onBoundary (n : ℤ) : Bool := n == 0 || n == 2

/-- Twelve different cores, each a core of the packing, each centred on a cube
edge (two coordinates on the cube's faces, one at the middle). -/
theorem edge_cores_on_edges :
    edgeCores.length = 12 ∧ edgeCores.Nodup ∧
    edgeCores.all (fun c => decide (OddPt c)) = true ∧
    edgeCores.all (fun c =>
      ([c.x, c.y, c.z].filter onBoundary).length == 2 &&
      ([c.x, c.y, c.z].filter (· == 1)).length == 1) = true := by
  decide

/-- An edge core is cut by the two cube faces through its centre into 4 equal
quarters (by its mirror symmetry); exactly one quarter lies in this cube. Volume
count in tetrahedron-units (core = 4 tetrahedra): 8 spikes + 1 core + 12 quarter
cores = 8 + 4 + 12 = 24 units, and the cube [0,2]³ holds 24 units (volume 8, with a
tetrahedron of edge √2 having volume 1/3). -/
theorem cube_volume_count :
    (8 : ℚ) * (1 / 3) + 4 * (1 / 3) + 12 * ((4 * (1 / 3)) / 4) = 2 ^ 3 := by norm_num

/-- The tetrahedron and core volumes used above, checked on the coordinates
(six times the volume, as a determinant). -/
theorem unit_volumes :
    |orient ⟨0,0,0⟩ ⟨1,1,0⟩ ⟨1,0,1⟩ ⟨0,1,1⟩| = 2 ∧
    ([[⟨1,1,2⟩,⟨1,1,0⟩,⟨2,1,1⟩,⟨1,2,1⟩], [⟨1,1,2⟩,⟨1,1,0⟩,⟨1,2,1⟩,⟨0,1,1⟩],
      [⟨1,1,2⟩,⟨1,1,0⟩,⟨0,1,1⟩,⟨1,0,1⟩], [⟨1,1,2⟩,⟨1,1,0⟩,⟨1,0,1⟩,⟨2,1,1⟩]].map
      (fun l : List V3 => |orient (l.getD 0 ⟨0,0,0⟩) (l.getD 1 ⟨0,0,0⟩)
        (l.getD 2 ⟨0,0,0⟩) (l.getD 3 ⟨0,0,0⟩)|)).sum = 8 := by decide

/-- Four cubes meet around every edge; each holds one quarter of the edge core,
so together they complete it into one whole core. -/
theorem four_quarters_make_a_core : (4 : ℚ) * (1 / 4) = 1 := by norm_num

end IMM.HoneycombAlternation

-- ======================================================================
-- Bridges between modules (IMM.Bridges)
-- ======================================================================

namespace IMM.Bridges

open IMM.GaussianPair

/-- Read an edge-frame Gaussian edge as a core Gaussian pair. -/
def edgeToPair (e : IMM.EdgeGrassmannian.GaussianEdge) : IMM.GaussianPair := ⟨e.re, e.im⟩

/-- Trace agrees between the edge module and the core. -/
theorem trace_edgeToPair (e : IMM.EdgeGrassmannian.GaussianEdge) :
    IMM.GaussianPair.trace (edgeToPair e) = IMM.EdgeGrassmannian.trace e := rfl

/-- The two norm definitions (`re*re + im*im` and `re^2 + im^2`) agree. -/
theorem norm_edgeToPair (e : IMM.EdgeGrassmannian.GaussianEdge) :
    IMM.GaussianPair.norm (edgeToPair e) = IMM.EdgeGrassmannian.normSq e := by
  simp [IMM.GaussianPair.norm, IMM.EdgeGrassmannian.normSq, edgeToPair]
  ring

/-- Conjugation commutes with the translation. -/
theorem conj_edgeToPair (e : IMM.EdgeGrassmannian.GaussianEdge) :
    edgeToPair (IMM.EdgeGrassmannian.conj e) = IMM.GaussianPair.conj (edgeToPair e) := rfl

/-- The edge module's anchor `1 + i` is the core's `onePlusI`. -/
theorem edge_anchor_is_onePlusI :
    edgeToPair IMM.EdgeGrassmannian.anchor = onePlusI := rfl

/-- The real-valued Gaussian pair `2 + i` of the numberline module has the same
norm as the core integer pair `twoPlusI`. -/
theorem numberline_anchor_norm_matches :
    IMM.NumberlineCompression.normSq IMM.NumberlineCompression.pairTwoOne =
      (IMM.GaussianPair.norm twoPlusI : ℝ) := by
  rw [IMM.NumberlineCompression.pairTwoOne_normSq, norm_twoPlusI_eq_five]
  norm_num

/-- Five spikes per deca is the norm of `2 + i`: 5 = (2 + i)(2 − i). -/
theorem spikes_per_deca_eq_norm_twoPlusI :
    (IMM.StellaDeca.displayedRing.spikesPerDeca : ℤ) = IMM.GaussianPair.norm twoPlusI := by
  rw [norm_twoPlusI_eq_five]; rfl

theorem spikes_per_deca_split :
    twoPlusI * conj twoPlusI = ⟨(IMM.StellaDeca.displayedRing.spikesPerDeca : ℤ), 0⟩ := by
  rw [twoPlusI_mul_conj_eq_five]; rfl

end IMM.Bridges
