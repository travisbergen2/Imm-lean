import Mathlib

/-!
IMM Hyperoperation-to-Deca Staircase Bridge

This module formalizes the discrete bridge suggested by the IMM construction:
finite complex tetration states are indexed along a staircase; each step
selects a deca spike position modulo five and a Stella node modulo four.

The index-to-geometry map is explicit. The actual 3D embedding, spatial rise,
and derivation of the step index from a continuous complex phase remain
geometric obligations.
-/

namespace IMM.HyperoperationDecaStaircase

noncomputable section

/-- Complex anchors used by the forward and conjugate/reverse tower branches. -/
def anchorPlus : ℂ := (2 : ℂ) + Complex.I
def anchorMinus : ℂ := (2 : ℂ) - Complex.I

/-- Principal complex power, matching the convention in the IMM anchor file. -/
def principalCpow (z w : ℂ) : ℂ :=
  Complex.exp (w * Complex.log z)

/-- Finite tetration recurrence. -/
def tetrate (base : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 => principalCpow base (tetrate base n)

def forwardTower (height : ℕ) : ℂ := tetrate anchorPlus height
def reverseTower (height : ℕ) : ℂ := tetrate anchorMinus height

/-- A discrete staircase step is identified with a tower height. -/
structure StairStep where
  towerHeight : ℕ

/-- Deca spike position selected cyclically from tower height. -/
def spikePosition (s : StairStep) : Fin 5 :=
  ⟨s.towerHeight % 5, Nat.mod_lt _ (by decide)⟩

/-- Stella node selected cyclically along the four-node ring. -/
def stellaNode (s : StairStep) : Fin 4 :=
  ⟨s.towerHeight % 4, Nat.mod_lt _ (by decide)⟩

/-- Staircase elevation in discrete units: one rise per tower-height step. -/
def staircaseRise (s : StairStep) : ℕ := s.towerHeight

/-- Advancing one tower level advances one deca spike counterclockwise
in the discrete five-position cycle. -/
theorem spikePosition_succ (n : ℕ) :
    spikePosition ⟨n + 1⟩ =
      ⟨(n % 5 + 1) % 5, Nat.mod_lt _ (by decide)⟩ := by
  simp [spikePosition, Nat.add_mod]

/-- The spike cycle closes after five staircase steps. -/
theorem spikePosition_period_five (n : ℕ) :
    spikePosition ⟨n + 5⟩ = spikePosition ⟨n⟩ := by
  apply Fin.ext
  simp [spikePosition]

/-- The Stella-node cycle closes after four staircase steps. -/
theorem stellaNode_period_four (n : ℕ) :
    stellaNode ⟨n + 4⟩ = stellaNode ⟨n⟩ := by
  apply Fin.ext
  simp [stellaNode]

/-- The stated deca spike parameter congruence, p ≡ 1 (mod 4). -/
def SpikeParameterCondition (p : ℕ) : Prop := p % 4 = 1

theorem canonical_spike_parameter :
    SpikeParameterCondition 5 := by
  norm_num [SpikeParameterCondition]

/-- The conjugate anchor product is five, matching the five spike positions. -/
theorem anchor_norm_product :
    (anchorPlus * anchorMinus) = (5 : ℂ) := by
  simp [anchorPlus, anchorMinus]
  linear_combination (-1 : ℂ) * Complex.I_sq

/-- A compact record couples tower state, deca position, Stella node,
and staircase rise at one indexed step. -/
structure StaircaseState where
  step : StairStep
  towerValue : ℂ
  towerValue_eq : towerValue = forwardTower step.towerHeight

def stateAt (n : ℕ) : StaircaseState :=
  ⟨⟨n⟩, forwardTower n, rfl⟩

theorem stateAt_spike (n : ℕ) :
    spikePosition (stateAt n).step = ⟨n % 5, Nat.mod_lt _ (by decide)⟩ := by
  rfl

theorem stateAt_stella (n : ℕ) :
    stellaNode (stateAt n).step = ⟨n % 4, Nat.mod_lt _ (by decide)⟩ := by
  rfl

/-! ### Additions: conjugate branch and the joint 20-step cycle -/

theorem anchorMinus_eq_star : anchorMinus = star anchorPlus := by
  simp [anchorPlus, anchorMinus, sub_eq_add_neg]

/-- The reverse (conjugate) tower is the complex conjugate of the forward tower
at every height. Only the base is passed to `Complex.log`, so the one branch
condition is that `2 + i` is off the negative real axis. -/
theorem reverseTower_eq_star_forwardTower (height : ℕ) :
    reverseTower height = star (forwardTower height) := by
  have harg : Complex.arg anchorPlus ≠ Real.pi := by
    rw [Ne, Complex.arg_eq_pi_iff]; simp [anchorPlus]
  have hl : Complex.log (star anchorPlus) = star (Complex.log anchorPlus) :=
    Complex.log_conj _ harg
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

/-- Spike position and Stella node return together only every 20 steps
(lcm of 5 and 4). -/
theorem joint_period_twenty (n : ℕ) :
    spikePosition ⟨n + 20⟩ = spikePosition ⟨n⟩ ∧
      stellaNode ⟨n + 20⟩ = stellaNode ⟨n⟩ := by
  constructor <;> apply Fin.ext <;> simp [spikePosition, stellaNode] <;> omega

/-- Within one 20-step cycle, the pair (spike, Stella node) identifies the step
uniquely: two steps with the same spike and the same node are 0 mod 20 apart. -/
theorem spike_and_node_determine_step_mod_twenty (m n : ℕ)
    (hs : spikePosition ⟨m⟩ = spikePosition ⟨n⟩)
    (hn : stellaNode ⟨m⟩ = stellaNode ⟨n⟩) :
    m % 20 = n % 20 := by
  have h5 := congrArg Fin.val hs
  have h4 := congrArg Fin.val hn
  simp [spikePosition, stellaNode] at h5 h4
  omega

end
end IMM.HyperoperationDecaStaircase
