import Mathlib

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
