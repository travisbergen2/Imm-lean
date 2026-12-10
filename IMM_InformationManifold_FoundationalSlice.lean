import Mathlib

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
