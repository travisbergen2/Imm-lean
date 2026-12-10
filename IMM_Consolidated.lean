import Mathlib

/-!
# IMM — Consolidated Lean Formalization

Six source files merged into one, in this order:
1. IMM_InformationManifold_FoundationalSlice  (namespace `IMM`)
2. IMM_TemporalCore_ObserverSpace_companion   (namespace `IMM`)
3. IMM_Anchor_ComplexExponentiation_fixed     (namespace `IMM.AnchorComplex`)
4. IMM_Anchor_Tetration_fixed                 (namespace `IMM.AnchorTetration`)
5. IMM_Anchor_Pentation_fixed                 (namespace `IMM.AnchorPentation`)
6. ObserverSpace                              (namespace `ObserverSpace`)

Every definition, theorem and comment from the sources is kept. The only
change: files 1 and 2 both defined `IMM.GaussianPair`, `gaussianTrace` and
`gaussianNorm`, which cannot coexist in one file. One shared copy is kept,
with a proof that the two norm formulas agree (`gaussianNorm_eq_mul_self`)
and proofs that file 2's edge points equal file 1's named points.

Files 3–5 each keep their own `anchorPlus`, `principalCpow`, etc. in their own
namespaces, exactly as written; they do not clash.
-/

-- ======================================================================
-- Source: IMM_InformationManifold_FoundationalSlice.lean
-- ======================================================================

/-!
# IMM: Information Manifold — Foundational Slice

Arithmetic identities here are Gaussian-integer computations. Manifold,
observer-slice, and rendering structures are definitions/scaffolds. No
interpretation connecting these structures to physical mass or consciousness
is claimed as a theorem. No `sorry`.
-/

namespace IMM

structure GaussianPair where
  re : ℤ
  im : ℤ
  deriving DecidableEq, Repr

instance : Add GaussianPair where
  add z w := ⟨z.re + w.re, z.im + w.im⟩

instance : Neg GaussianPair where
  neg z := ⟨-z.re, -z.im⟩

instance : Sub GaussianPair where
  sub z w := z + (-w)

instance : Mul GaussianPair where
  mul z w := ⟨z.re * w.re - z.im * w.im,
               z.re * w.im + z.im * w.re⟩

def conjugate (z : GaussianPair) : GaussianPair := ⟨z.re, -z.im⟩
def gaussianNorm (z : GaussianPair) : ℤ := z.re ^ 2 + z.im ^ 2
def gaussianTrace (z : GaussianPair) : ℤ := 2 * z.re

def oneGaussian : GaussianPair := ⟨1, 0⟩
def imaginaryUnit : GaussianPair := ⟨0, 1⟩
def firstImaginedPair : GaussianPair := ⟨1, 1⟩
def anchoredPoint : GaussianPair := ⟨2, 2⟩
def twoPlusI : GaussianPair := ⟨2, 1⟩

theorem i_mul_neg_i_eq_one :
    imaginaryUnit * (-imaginaryUnit) = oneGaussian := by decide

theorem one_plus_one_eq_two : (1 : ℤ) + 1 = 2 := by norm_num

theorem first_pair_sum :
    firstImaginedPair + conjugate firstImaginedPair = ⟨2, 0⟩ := by decide

theorem first_pair_product :
    firstImaginedPair * conjugate firstImaginedPair = ⟨2, 0⟩ := by decide

theorem first_pair_norm : gaussianNorm firstImaginedPair = 2 := by
  norm_num [gaussianNorm, firstImaginedPair]

theorem first_pair_trace : gaussianTrace firstImaginedPair = 2 := by
  norm_num [gaussianTrace, firstImaginedPair]

/-- For `2+i`, the ordered pair `(trace,norm)` equals `(4,5)`. -/
theorem two_plus_i_trace_norm :
    (gaussianTrace twoPlusI, gaussianNorm twoPlusI) = (4, 5) := by
  norm_num [gaussianTrace, gaussianNorm, twoPlusI]

theorem norm_nonnegative (z : GaussianPair) : 0 ≤ gaussianNorm z := by
  unfold gaussianNorm
  positivity

/-- Signed displacement from the chosen anchor `(2,2)`. -/
def anchorTail (z : GaussianPair) : GaussianPair :=
  ⟨z.re - anchoredPoint.re, z.im - anchoredPoint.im⟩

def fromAnchorTail (tail : GaussianPair) : GaussianPair :=
  ⟨anchoredPoint.re + tail.re, anchoredPoint.im + tail.im⟩

theorem anchor_tail_at_anchor : anchorTail anchoredPoint = ⟨0, 0⟩ := by decide

theorem reconstruct_from_tail (z : GaussianPair) :
    fromAnchorTail (anchorTail z) = z := by
  cases z with
  | mk re im =>
    simp [fromAnchorTail, anchorTail, anchoredPoint]

theorem tail_reconstruct (tail : GaussianPair) :
    anchorTail (fromAnchorTail tail) = tail := by
  cases tail with
  | mk re im =>
    simp [fromAnchorTail, anchorTail, anchoredPoint]

/-- A labeled finite window of the coordinate domain. -/
structure ResolutionWindow where
  lower : ℤ
  upper : ℤ
  resolution : ℕ
  ordered : lower ≤ upper

def inWindow (window : ResolutionWindow) (x : ℤ) : Prop :=
  window.lower ≤ x ∧ x ≤ window.upper

structure ObserverSlice where
  window : ResolutionWindow
  sample : ℤ

def observerSees (slice : ObserverSlice) : Prop :=
  inWindow slice.window slice.sample

def finerThan (coarse fine : ResolutionWindow) : Prop :=
  coarse.resolution ≤ fine.resolution

theorem finerThan_refl (window : ResolutionWindow) : finerThan window window := by
  exact Nat.le_refl _

theorem finerThan_trans (a b c : ResolutionWindow)
    (hab : finerThan a b) (hbc : finerThan b c) : finerThan a c := by
  exact Nat.le_trans hab hbc

/-- A point carries a coordinate label, window, and anchor-relative tail. -/
structure ManifoldPoint where
  label : ℤ
  window : ResolutionWindow
  tail : GaussianPair

/-- Abstract information manifold with a structural transition relation. -/
structure InformationManifold where
  Point : Type
  transition : Point → Point → Prop

structure ObserverScan (M : InformationManifold) where
  selected : M.Point

def observerDisagreement {M : InformationManifold}
    (a b : ObserverScan M) : Prop :=
  a.selected ≠ b.selected

abbrev OperationLevel := ℕ

structure RenderedScalar where
  value : ℝ
  level : OperationLevel

/-- A rendering rule is model-supplied; no physical law is implied. -/
structure RenderingRule where
  render : OperationLevel → GaussianPair → RenderedScalar

def massRendering (rule : RenderingRule) (level : OperationLevel)
    (state : GaussianPair) : RenderedScalar :=
  rule.render level state

end IMM

#print axioms IMM.i_mul_neg_i_eq_one
#print axioms IMM.first_pair_sum
#print axioms IMM.first_pair_product
#print axioms IMM.first_pair_norm
#print axioms IMM.first_pair_trace
#print axioms IMM.two_plus_i_trace_norm
#print axioms IMM.reconstruct_from_tail
#print axioms IMM.tail_reconstruct
#print axioms IMM.finerThan_refl
#print axioms IMM.finerThan_trans

-- ======================================================================
-- Source: IMM_TemporalCore_ObserverSpace_companion.lean
-- ======================================================================

namespace IMM

/-
Formal scaffold for the user's observer-space / temporal-core geometry.
This encodes the proposed seven-way transition as model data, not as an
established physical law.
-/

structure ObserverSpace where
  stateId : Nat
  deriving DecidableEq, Repr

structure TemporalCore where
  coreId : Nat
  deriving DecidableEq, Repr

/-- Ordinary observer configuration with n indexed successor options. -/
structure OrdinaryConfiguration (n : Nat) where
  current : ObserverSpace
  temporalCore : TemporalCore
  nextOptions : Fin n → ObserverSpace

/-- An observer configuration after reflecting on and absorbing its time-core. -/
structure TemporalReflectiveConfiguration where
  current : ObserverSpace
  absorbedCore : TemporalCore
  nextOptions : Fin 7 → ObserverSpace

/-- Seven-option ordinary configuration, the case used by this model. -/
abbrev OrdinarySeven := OrdinaryConfiguration 7

/-- Temporal reflection absorbs the core while retaining seven successor slots. -/
def reflectOnTime (cfg : OrdinarySeven) : TemporalReflectiveConfiguration where
  current := cfg.current
  absorbedCore := cfg.temporalCore
  nextOptions := cfg.nextOptions

theorem reflectOnTime_current (cfg : OrdinarySeven) :
    (reflectOnTime cfg).current = cfg.current := by
  rfl

theorem reflectOnTime_absorbs_core (cfg : OrdinarySeven) :
    (reflectOnTime cfg).absorbedCore = cfg.temporalCore := by
  rfl

theorem reflected_successor_slots : Fintype.card (Fin 7) = 7 := by
  rfl

/-- External and internal observer perspectives represented as a pair. -/
structure ObserverPair where
  external : ObserverSpace
  internal : ObserverSpace

/-- Geometric core: two perspectives, a temporal core, and seven possible next spaces. -/
structure GeometricObserverCore where
  perspectives : ObserverPair
  temporal : TemporalCore
  ordinaryOptions : Fin 7 → ObserverSpace

def reflectGeometricCore (g : GeometricObserverCore) :
    TemporalReflectiveConfiguration where
  current := g.perspectives.external
  absorbedCore := g.temporal
  nextOptions := g.ordinaryOptions

theorem reflectGeometricCore_external (g : GeometricObserverCore) :
    (reflectGeometricCore g).current = g.perspectives.external := by
  rfl

theorem reflectGeometricCore_absorbs_temporal (g : GeometricObserverCore) :
    (reflectGeometricCore g).absorbedCore = g.temporal := by
  rfl

/-
Consolidation note: the original TemporalCore file defined its own
`GaussianPair`, `gaussianTrace` and `gaussianNorm`. They duplicate the ones in
the Foundational Slice section above (same fields, same trace), so the single
shared definition is used here. The original norm was written
`re * re + im * im`; the theorem below proves it equals the shared
`re ^ 2 + im ^ 2` for every z, so nothing is lost.
-/

theorem gaussianNorm_eq_mul_self (z : GaussianPair) :
    gaussianNorm z = z.re * z.re + z.im * z.im := by
  unfold gaussianNorm; ring

def edge_i : GaussianPair := ⟨0, 1⟩
def edge_one_plus_i : GaussianPair := ⟨1, 1⟩
def edge_two_plus_i : GaussianPair := ⟨2, 1⟩

theorem trace_i : gaussianTrace edge_i = 0 := by
  norm_num [gaussianTrace, edge_i]

theorem norm_i : gaussianNorm edge_i = 1 := by
  norm_num [gaussianNorm, edge_i]

theorem trace_one_plus_i : gaussianTrace edge_one_plus_i = 2 := by
  norm_num [gaussianTrace, edge_one_plus_i]

theorem norm_one_plus_i : gaussianNorm edge_one_plus_i = 2 := by
  norm_num [gaussianNorm, edge_one_plus_i]

theorem trace_two_plus_i : gaussianTrace edge_two_plus_i = 4 := by
  norm_num [gaussianTrace, edge_two_plus_i]

theorem norm_two_plus_i : gaussianNorm edge_two_plus_i = 5 := by
  norm_num [gaussianNorm, edge_two_plus_i]

/-- The TemporalCore edge `2 + i` is the same point as `twoPlusI`. -/
theorem edge_two_plus_i_eq_twoPlusI : edge_two_plus_i = twoPlusI := rfl

/-- The TemporalCore edge `1 + i` is the same point as `firstImaginedPair`. -/
theorem edge_one_plus_i_eq_firstImaginedPair :
    edge_one_plus_i = firstImaginedPair := rfl

/-- The TemporalCore edge `i` is the same point as `imaginaryUnit`. -/
theorem edge_i_eq_imaginaryUnit : edge_i = imaginaryUnit := rfl

/-!
## Companion results (Claude, 2026-12-09)

Two facts about the reflection maps above, proved rather than assumed:
1. `reflectOnTime` loses nothing: it is a bijection, undone exactly by
   `unreflectOnTime`. In this model "absorbing the core" is a relabelling.
2. `reflectGeometricCore` does lose information: it forgets the internal
   perspective, so two cores that differ only there reflect to the same thing.
-/

/-- The inverse of `reflectOnTime`: put the absorbed core back. -/
def unreflectOnTime (r : TemporalReflectiveConfiguration) : OrdinarySeven where
  current := r.current
  temporalCore := r.absorbedCore
  nextOptions := r.nextOptions

theorem unreflect_reflect (cfg : OrdinarySeven) :
    unreflectOnTime (reflectOnTime cfg) = cfg := by
  cases cfg; rfl

theorem reflect_unreflect (r : TemporalReflectiveConfiguration) :
    reflectOnTime (unreflectOnTime r) = r := by
  cases r; rfl

/-- Reflection on time is an exact correspondence: nothing is lost or added. -/
def reflectOnTimeEquiv : OrdinarySeven ≃ TemporalReflectiveConfiguration where
  toFun := reflectOnTime
  invFun := unreflectOnTime
  left_inv := unreflect_reflect
  right_inv := reflect_unreflect

theorem reflectOnTime_injective : Function.Injective reflectOnTime :=
  reflectOnTimeEquiv.injective

theorem reflectOnTime_surjective : Function.Surjective reflectOnTime :=
  reflectOnTimeEquiv.surjective

/-- Exactly what geometric reflection keeps: two cores reflect to the same
configuration iff they agree on the external view, the temporal core and the
seven options. The internal view plays no part. -/
theorem reflectGeometricCore_eq_iff (g h : GeometricObserverCore) :
    reflectGeometricCore g = reflectGeometricCore h ↔
      g.perspectives.external = h.perspectives.external ∧
      g.temporal = h.temporal ∧ g.ordinaryOptions = h.ordinaryOptions := by
  constructor
  · intro e
    exact ⟨congrArg TemporalReflectiveConfiguration.current e,
      congrArg TemporalReflectiveConfiguration.absorbedCore e,
      congrArg TemporalReflectiveConfiguration.nextOptions e⟩
  · rintro ⟨h1, h2, h3⟩
    simp only [reflectGeometricCore, h1, h2, h3]

/-- Changing only the internal perspective does not change the reflection. -/
theorem reflectGeometricCore_ignores_internal (g : GeometricObserverCore)
    (s : ObserverSpace) :
    reflectGeometricCore
        { g with perspectives := { g.perspectives with internal := s } } =
      reflectGeometricCore g := by
  rfl

/-- Geometric reflection is not injective: the internal view is lost. -/
theorem reflectGeometricCore_not_injective :
    ¬ Function.Injective reflectGeometricCore := by
  intro hinj
  let g : GeometricObserverCore :=
    ⟨⟨⟨0⟩, ⟨0⟩⟩, ⟨0⟩, fun _ => ⟨0⟩⟩
  let g' : GeometricObserverCore :=
    ⟨⟨⟨0⟩, ⟨1⟩⟩, ⟨0⟩, fun _ => ⟨0⟩⟩
  have h : g = g' := hinj rfl
  have : (0 : Nat) = 1 :=
    congrArg (fun x : GeometricObserverCore => x.perspectives.internal.stateId) h
  exact absurd this (by decide)

end IMM

-- ======================================================================
-- Source: IMM_Anchor_ComplexExponentiation_fixed.lean
-- ======================================================================

/-!
IMM Anchor Complex Exponentiation
---------------------------------
Second layer of the IMM anchor study.

Anchor:
  z = 2 + I
  zbar = 2 - I

Complex exponentiation is defined explicitly using the principal complex logarithm:
  cpow z w := exp (w * log z)

This is a chosen convention, not a claim that all complex hyperoperation extensions
are unique. The module establishes exact foundational identities and records the
principal-power outputs symbolically for further analysis.
-/

namespace IMM.AnchorComplex

noncomputable section

def anchorPlus : ℂ := (2 : ℂ) + Complex.I
def anchorMinus : ℂ := (2 : ℂ) - Complex.I

def conjugateAnchor (z : ℂ) : ℂ := star z

/-- Chosen principal-branch definition of complex exponentiation. -/
def principalCpow (z w : ℂ) : ℂ :=
  Complex.exp (w * Complex.log z)

def plusExponentOutput : ℂ :=
  principalCpow anchorPlus anchorMinus

def reverseExponentOutput : ℂ :=
  principalCpow anchorMinus anchorPlus

theorem anchorPlus_eq : anchorPlus = (2 : ℂ) + Complex.I := by
  rfl

theorem anchorMinus_eq : anchorMinus = (2 : ℂ) - Complex.I := by
  rfl

theorem anchor_conjugate :
    conjugateAnchor anchorPlus = anchorMinus := by
  simp [conjugateAnchor, anchorPlus, anchorMinus, sub_eq_add_neg]

theorem anchor_sum :
    anchorPlus + anchorMinus = (4 : ℂ) := by
  simp [anchorPlus, anchorMinus]
  ring

theorem anchor_product :
    anchorPlus * anchorMinus = (5 : ℂ) := by
  simp [anchorPlus, anchorMinus]
  linear_combination (-1 : ℂ) * Complex.I_sq

theorem principalCpow_definition (z w : ℂ) :
    principalCpow z w = Complex.exp (w * Complex.log z) := by
  rfl

theorem plusExponentOutput_definition :
    plusExponentOutput =
      Complex.exp (anchorMinus * Complex.log anchorPlus) := by
  rfl

theorem reverseExponentOutput_definition :
    reverseExponentOutput =
      Complex.exp (anchorPlus * Complex.log anchorMinus) := by
  rfl

/--
The exponentiation outputs are retained as complex values. Numerical approximations
and claims about their phase/conjugacy are intentionally deferred until a chosen
branch convention and corresponding lemmas are verified.
-/
structure ComplexObservation where
  value : ℂ
  magnitude : ℝ
  phase : ℝ

def observePlusExponent : ComplexObservation :=
  ⟨plusExponentOutput, ‖plusExponentOutput‖, Complex.arg plusExponentOutput⟩

def observeReverseExponent : ComplexObservation :=
  ⟨reverseExponentOutput, ‖reverseExponentOutput‖, Complex.arg reverseExponentOutput⟩

theorem observePlusExponent_value :
    observePlusExponent.value = plusExponentOutput := by
  rfl

theorem observeReverseExponent_value :
    observeReverseExponent.value = reverseExponentOutput := by
  rfl

end

end IMM.AnchorComplex

namespace IMM.AnchorComplex
noncomputable section
theorem anchorPlus_arg_ne_pi : Complex.arg anchorPlus ≠ Real.pi := by
  rw [Ne, Complex.arg_eq_pi_iff]
  simp [anchorPlus]

/-- The two exponent outputs are complex conjugates of each other. -/
theorem reverse_eq_conj_plus :
    reverseExponentOutput = star plusExponentOutput := by
  have hc : anchorMinus = star anchorPlus := anchor_conjugate.symm
  have hl : Complex.log (star anchorPlus) = star (Complex.log anchorPlus) :=
    Complex.log_conj _ anchorPlus_arg_ne_pi
  have he : ∀ x : ℂ, star (Complex.exp x) = Complex.exp (star x) :=
    fun x => (Complex.exp_conj x).symm
  unfold reverseExponentOutput plusExponentOutput principalCpow
  rw [hc, hl, he, star_mul', star_star]
end
end IMM.AnchorComplex

-- ======================================================================
-- Source: IMM_Anchor_Tetration_fixed.lean
-- ======================================================================

/-!
IMM Anchor Tetration Layer
--------------------------
Finite-height tetration using the chosen principal complex power convention:

  tower(base, 0)     = 1
  tower(base, n + 1) = principalCpow base (tower(base, n))

This is one explicit convention. Complex tetration extensions are not unique.
Conjugacy preservation IS proved here (reverseTower_eq_star_forwardTower).
Revision note (Claude, 2026-12-08): only the base is ever passed to Complex.log,
so the single branch condition is arg(2 + i) ≠ π; intermediate tower values
are exponents, never logged.
-/

namespace IMM.AnchorTetration

noncomputable section

def anchorPlus : ℂ := (2 : ℂ) + Complex.I
def anchorMinus : ℂ := (2 : ℂ) - Complex.I

/-- Principal-branch complex power: exp (w * log z). -/
def principalCpow (z w : ℂ) : ℂ :=
  Complex.exp (w * Complex.log z)

/-- Finite-height tetration under the convention documented above. -/
def tetrate (base : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => principalCpow base (tetrate base n)

def forwardTower (height : ℕ) : ℂ :=
  tetrate anchorPlus height

def reverseTower (height : ℕ) : ℂ :=
  tetrate anchorMinus height

def observe (z : ℂ) : ℝ × ℝ :=
  (‖z‖, Complex.arg z)

theorem tetrate_height_zero (base : ℂ) :
    tetrate base 0 = 1 := by
  rfl

theorem tetrate_height_one (base : ℂ) :
    tetrate base 1 = principalCpow base 1 := by
  rfl

theorem forward_height_zero :
    forwardTower 0 = 1 := by
  rfl

theorem reverse_height_zero :
    reverseTower 0 = 1 := by
  rfl

theorem forward_height_one :
    forwardTower 1 = principalCpow anchorPlus 1 := by
  rfl

theorem reverse_height_one :
    reverseTower 1 = principalCpow anchorMinus 1 := by
  rfl

theorem principalCpow_eq_exp_log (z w : ℂ) :
    principalCpow z w = Complex.exp (w * Complex.log z) := by
  rfl

theorem forward_observation_definition (height : ℕ) :
    observe (forwardTower height) =
      (‖forwardTower height‖, Complex.arg (forwardTower height)) := by
  rfl

theorem reverse_observation_definition (height : ℕ) :
    observe (reverseTower height) =
      (‖reverseTower height‖, Complex.arg (reverseTower height)) := by
  rfl

/-
Earlier draft left conjugacy as a research obligation, on the worry that
intermediate tower values might cross the logarithm's branch cut. They are
never logged (only the base is), so the obligation is discharged below.
-/

theorem anchorPlus_arg_ne_pi : Complex.arg anchorPlus ≠ Real.pi := by
  rw [Ne, Complex.arg_eq_pi_iff]
  simp [anchorPlus]

theorem anchorMinus_eq_star : anchorMinus = star anchorPlus := by
  simp [anchorPlus, anchorMinus, sub_eq_add_neg]

/-- At every finite height the reverse tower is the complex conjugate of the
forward tower. Only the base is ever passed to `Complex.log`, so the only
branch condition needed is that the anchor 2 + i is off the negative real axis. -/
theorem reverseTower_eq_star_forwardTower (height : ℕ) :
    reverseTower height = star (forwardTower height) := by
  have hl : Complex.log (star anchorPlus) = star (Complex.log anchorPlus) :=
    Complex.log_conj _ anchorPlus_arg_ne_pi
  have he : ∀ x : ℂ, star (Complex.exp x) = Complex.exp (star x) :=
    fun x => (Complex.exp_conj x).symm
  induction height with
  | zero => simp [reverseTower, forwardTower, tetrate]
  | succ n ih =>
    have ih' : tetrate anchorMinus n = star (tetrate anchorPlus n) := ih
    show principalCpow anchorMinus (tetrate anchorMinus n) =
      star (principalCpow anchorPlus (tetrate anchorPlus n))
    unfold principalCpow
    rw [ih', anchorMinus_eq_star, hl, he, star_mul']

end
end IMM.AnchorTetration

-- ======================================================================
-- Source: IMM_Anchor_Pentation_fixed.lean
-- ======================================================================

/-!
IMM Anchor Pentation Layer
--------------------------
This module builds a pentation recurrence over the finite-height tetration
convention in IMM.AnchorTetration.

Important type issue:
  tetrate : ℂ → ℕ → ℂ
Its tower height is natural-valued, while a previous pentation result is complex.
To feed a previous result back as a tetration height, this module requires an
explicit height encoding ℂ → ℕ. That encoding is a modeling choice (e.g. an
observer/quantization rule), not a canonical operation on complex numbers.

Recurrence:
  pentate base encode 0     = 1
  pentate base encode (n+1) = tetrate base (encode (pentate base encode n))

This is therefore a parameterized IMM pentation convention, not a claim that
complex pentation has a unique standard extension.
-/

namespace IMM.AnchorPentation

noncomputable section

def anchorPlus : ℂ := (2 : ℂ) + Complex.I
def anchorMinus : ℂ := (2 : ℂ) - Complex.I

/-- The same principal-branch complex power used in the verified tetration file. -/
def principalCpow (z w : ℂ) : ℂ :=
  Complex.exp (w * Complex.log z)

/-- Finite-height tetration convention: T₀(base)=1, Tₙ₊₁(base)=base^(Tₙ(base)). -/
def tetrate (base : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => principalCpow base (tetrate base n)

/--
Explicit encoding from a complex pentation state to a natural tower height.
The caller supplies this rule; no implicit rounding is assumed.
-/
abbrev HeightEncoding := ℂ → ℕ

/-- Parameterized finite pentation recurrence over the selected tetration. -/
def pentate (base : ℂ) (encode : HeightEncoding) : ℕ → ℂ
  | 0 => 1
  | n + 1 => tetrate base (encode (pentate base encode n))

def forwardPentation (encode : HeightEncoding) (steps : ℕ) : ℂ :=
  pentate anchorPlus encode steps

def reversePentation (encode : HeightEncoding) (steps : ℕ) : ℂ :=
  pentate anchorMinus encode steps

def observe (z : ℂ) : ℝ × ℝ :=
  (‖z‖, Complex.arg z)

theorem pentate_zero (base : ℂ) (encode : HeightEncoding) :
    pentate base encode 0 = 1 := by
  rfl

theorem pentate_succ (base : ℂ) (encode : HeightEncoding) (n : ℕ) :
    pentate base encode (n + 1) =
      tetrate base (encode (pentate base encode n)) := by
  rfl

theorem forwardPentation_zero (encode : HeightEncoding) :
    forwardPentation encode 0 = 1 := by
  rfl

theorem reversePentation_zero (encode : HeightEncoding) :
    reversePentation encode 0 = 1 := by
  rfl

theorem forwardPentation_succ (encode : HeightEncoding) (n : ℕ) :
    forwardPentation encode (n + 1) =
      tetrate anchorPlus (encode (forwardPentation encode n)) := by
  rfl

theorem reversePentation_succ (encode : HeightEncoding) (n : ℕ) :
    reversePentation encode (n + 1) =
      tetrate anchorMinus (encode (reversePentation encode n)) := by
  rfl

theorem forward_observation_definition (encode : HeightEncoding) (steps : ℕ) :
    observe (forwardPentation encode steps) =
      (‖forwardPentation encode steps‖,
       Complex.arg (forwardPentation encode steps)) := by
  rfl

theorem reverse_observation_definition (encode : HeightEncoding) (steps : ℕ) :
    observe (reversePentation encode steps) =
      (‖reversePentation encode steps‖,
       Complex.arg (reversePentation encode steps)) := by
  rfl

/-
Revision note (Claude, 2026-12-08): the original closing note here was written as a
doc comment with no declaration after it, which Lean rejects. The note's open
question is answered below: conjugacy holds at every step whenever the height
encoding cannot tell a value from its conjugate (`ConjugateBlind`). That
condition is sufficient; it is not shown to be necessary.
-/

theorem anchorPlus_arg_ne_pi : Complex.arg anchorPlus ≠ Real.pi := by
  rw [Ne, Complex.arg_eq_pi_iff]
  simp [anchorPlus]

theorem anchorMinus_eq_star : anchorMinus = star anchorPlus := by
  simp [anchorPlus, anchorMinus, sub_eq_add_neg]

/-- Tetration conjugacy at every height (same proof as the tetration file;
restated here because this module redefines `tetrate` locally). -/
theorem tetrate_anchorMinus_eq_star (height : ℕ) :
    tetrate anchorMinus height = star (tetrate anchorPlus height) := by
  have hl : Complex.log (star anchorPlus) = star (Complex.log anchorPlus) :=
    Complex.log_conj _ anchorPlus_arg_ne_pi
  have he : ∀ x : ℂ, star (Complex.exp x) = Complex.exp (star x) :=
    fun x => (Complex.exp_conj x).symm
  induction height with
  | zero => simp [tetrate]
  | succ n ih =>
    show principalCpow anchorMinus (tetrate anchorMinus n) =
      star (principalCpow anchorPlus (tetrate anchorPlus n))
    unfold principalCpow
    rw [ih, anchorMinus_eq_star, hl, he, star_mul']

/-- A height encoding that gives a value and its conjugate the same height
(for example, any rule that reads only the magnitude ‖z‖). -/
def ConjugateBlind (encode : HeightEncoding) : Prop :=
  ∀ z : ℂ, encode (star z) = encode z

/-- With a conjugate-blind encoding, the reverse pentation is the complex
conjugate of the forward pentation at every step. -/
theorem reversePentation_eq_star_forwardPentation
    (encode : HeightEncoding) (hblind : ConjugateBlind encode) (steps : ℕ) :
    reversePentation encode steps = star (forwardPentation encode steps) := by
  induction steps with
  | zero => simp [reversePentation, forwardPentation, pentate]
  | succ n ih =>
    rw [reversePentation_succ, forwardPentation_succ, ih, hblind]
    exact tetrate_anchorMinus_eq_star _


end
end IMM.AnchorPentation

-- ======================================================================
-- Source: ObserverSpace.lean
-- ======================================================================

/-
  ObserverSpace.lean — Observer plurality, privacy, and internal-state distinction.
  Core Lean 4; intended to be checked without Mathlib.

  PURPOSE
  Formalize a minimal observer-space model in which:
  * a shared world can be projected differently by distinct observers;
  * observers may have private internal states not recoverable from public output;
  * distinct internal states can serve as a formal proxy for distinct qualia-states.

  FENCE / INTERPRETATION
  These are mathematical results about the definitions below. The file does NOT
  prove that internal states are phenomenal qualia, that consciousness exists
  in any particular architecture, or that observer-space generates physical
  reality. Those are philosophical and/or empirical claims requiring further
  definitions and evidence.

  No `sorry`; no additional axioms are introduced.
-/

namespace ObserverSpace

/-! ## 1. Observer spaces as projections from a shared world -/

/-- An observer's accessible space is represented by a projection from worlds. -/
structure Observer (W O : Type) where
  project : W → O

/-- Two observers need not produce the same representation of the same world. -/
def observerA : Observer Bool Bool :=
  { project := fun w => w }

def observerB : Observer Bool Bool :=
  { project := fun _ => false }

/-- For a concrete shared world, the two observer projections differ. -/
theorem observer_projections_can_differ :
    observerA.project true ≠ observerB.project true := by
  decide

/-- The observer index set has at least two members (true and false). -/
theorem multiple_observers_exist : (true : Bool) ≠ false := by
  decide

/-! ## 2. A family of observer spaces -/

/-- A family indexed by observer identity. Each index has its own projection. -/
def observerFamily : Bool → Observer Bool Bool
  | true  => observerA
  | false => observerB

/-- A shared world does not force observer outputs to be identical. -/
theorem family_not_uniform :
    (observerFamily true).project true ≠
      (observerFamily false).project true := by
  exact observer_projections_can_differ

/-! ## 3. Privacy: public output need not determine private state -/

/-- A minimal observer with private state and a public reporting function. -/
structure PrivateObserver (World Private Public : Type) where
  perceive : World → Private
  report : Private → Public

/-- Two private states may be merged by the public reporting channel. -/
def privateExample : PrivateObserver Bool Bool Bool where
  perceive := fun w => w
  report := fun _ => false

/-- Distinct private states can yield exactly the same public report. -/
theorem private_state_not_recoverable_from_report :
    privateExample.report true = privateExample.report false ∧
    true ≠ false := by
  exact ⟨rfl, by decide⟩

/-- No decoder from public report can recover both private states in this
    example, because the reports are equal while the private states differ. -/
theorem no_exact_private_decoder (decode : Bool → Bool) :
    ¬ (decode (privateExample.report true) = true ∧
       decode (privateExample.report false) = false) := by
  intro h
  have reportsEqual :
      privateExample.report true = privateExample.report false := rfl
  rw [reportsEqual] at h
  exact Bool.noConfusion (h.1.symm.trans h.2)

/-! ## 4. Qualia-state proxy: distinct internal states -/

/-- A formal placeholder for an observer's internal experiential state.
    Calling it a `QualiaState` is a modeling label, not a proof of phenomenal
    consciousness. -/
abbrev QualiaState := Bool

/-- A witness that two observer-indexed internal states can differ. -/
def qualiaState : Bool → QualiaState
  | true  => true
  | false => false

theorem qualia_states_can_differ :
    qualiaState true ≠ qualiaState false := by
  decide

/-- Private experiential states can differ while public reports agree. -/
theorem private_qualia_public_agreement :
    qualiaState true ≠ qualiaState false ∧
    privateExample.report (qualiaState true) =
      privateExample.report (qualiaState false) := by
  exact ⟨by decide, rfl⟩

/-! ## 5. Scope of the result -/

/-- The formal core: plurality, differing projections, and privacy-by-merging
    coexist in this toy model. -/
theorem observer_space_core :
    (observerFamily true).project true ≠
      (observerFamily false).project true ∧
    privateExample.report true = privateExample.report false ∧
    qualiaState true ≠ qualiaState false := by
  exact ⟨family_not_uniform, rfl, by decide⟩

end ObserverSpace

/-! ## Axiom audit -/
#print axioms ObserverSpace.observer_projections_can_differ
#print axioms ObserverSpace.multiple_observers_exist
#print axioms ObserverSpace.family_not_uniform
#print axioms ObserverSpace.private_state_not_recoverable_from_report
#print axioms ObserverSpace.no_exact_private_decoder
#print axioms ObserverSpace.qualia_states_can_differ
#print axioms ObserverSpace.private_qualia_public_agreement
#print axioms ObserverSpace.observer_space_core
