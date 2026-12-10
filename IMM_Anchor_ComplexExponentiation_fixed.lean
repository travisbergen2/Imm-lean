import Mathlib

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
