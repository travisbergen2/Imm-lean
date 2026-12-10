import Mathlib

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

