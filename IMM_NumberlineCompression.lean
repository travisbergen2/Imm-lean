import Mathlib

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
