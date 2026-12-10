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
