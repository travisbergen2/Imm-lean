import Mathlib

/-!
IMM Edge–Hilbert–Positive Grassmannian scaffold.

Formalizes Gaussian edge invariants, a conjugate-pair Hilbert vector,
and the 2×3 Plücker positivity predicate. It does not claim that the
full recursive Stella mesh satisfies positivity; that needs a concrete
incidence/matrix construction and proof.
-/

namespace IMM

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

end IMM
