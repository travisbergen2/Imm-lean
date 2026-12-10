/-
  SealedRoom.lean — "The Difference Between Knowing and Being Told," run through Lean.
  For Travis Bergen, 2026-11-19. Core Lean only (no Mathlib), checked on Lean 4.36.0.

  THE PICTURE: an observer never touches the world. The world `W` reaches it only
  through `sense : W → S` (nerves), and what it experiences is `model : S → M`
  (the brain's best guess about what caused the signals). Experience is the
  composite `model ∘ sense`. Testimony, consensus and AI are further links on
  the same chain.

  DEFINITIONS (fixed once, used the same way throughout)
  * being told — holding a claim whose source is someone else's report.
  * knowing    — holding a claim whose source is a check against evidence.
  * model      — the map from signals to experience.

  WHAT THIS FILE PROVES
  A. The sealed room: if two worlds send the same signals, the observer's
     experience is identical, and no test run on experience can tell them apart.
  B. Agreement is not reality: every observer can agree on an experience while
     the world says otherwise (the blind-spot case, as a concrete witness).
  C. The fill-in: a gap filled with a guess looks exactly like a real signal
     that reads the same as the guess. From inside, the gap is invisible.
  D. The telephone chain: once a link loses a distinction, no later link can
     restore it; testimony and AI inherit every loss made at the senses.
  E. Repetition is not verification: retelling a told claim any number of
     times raises its count but never changes its source to "checked".
  F. The loop: a newer perspective is not automatically more accurate.

  FENCE
  * Everything here is logic about the picture. It holds for any types and maps
    put in the slots. None of it is a fact about brains, eyes, money, or AI.
  * NOT in Lean, and not claimed here: that brains actually work as
    `model ∘ sense`; that the human blind spot exists; the 2015 dress photo;
    Bartlett's serial-reproduction experiments (1932); the TruthfulQA results
    (2021); the masking account (firsthand testimony); the money section. Those
    are empirical findings or testimony, to be checked against their sources.
  * The essay's interpretation of these theorems is Travis's. The file
    certifies only the logic and does not pretend otherwise.
  * No `sorry`, no extra axioms. Check with `#print axioms` at the bottom.
-/

namespace SealedRoom

/-! ## A. The sealed room -/

/-- An observer: signals from the world, and a model built from the signals. -/
structure Observer (W S M : Type) where
  sense : W → S
  model : S → M

/-- What the observer experiences: the model of the signals, never the world. -/
def Observer.experience {W S M : Type} (o : Observer W S M) (w : W) : M :=
  o.model (o.sense w)

/-- Same signals, same experience, whatever the worlds behind them. -/
theorem sealed {W S M : Type} (o : Observer W S M) {w₁ w₂ : W}
    (h : o.sense w₁ = o.sense w₂) : o.experience w₁ = o.experience w₂ := by
  unfold Observer.experience
  rw [h]

/-- No test run on experience can separate two worlds the senses merged. -/
theorem no_inside_test {W S M : Type} (o : Observer W S M) (test : M → Bool)
    {w₁ w₂ : W} (h : o.sense w₁ = o.sense w₂) :
    test (o.experience w₁) = test (o.experience w₂) := by
  rw [sealed o h]

/-! ## B. Agreement is not reality

The blind-spot case. The world: is there a hole in the visual field
(`true` = yes)? The signal from the hole is nothing (`Unit`). Every observer's
model reports "no hole" (`false`). -/

/-- An observer of the hole: its senses send nothing; its model reports no hole. -/
def holeObserver : Observer Bool Unit Bool where
  sense := fun _ => ()
  model := fun _ => false

/-- Any number of such observers agree, completely, and the hole is there anyway. -/
theorem agreement_not_reality (n : Nat) :
    (∀ _i : Fin n, holeObserver.experience true = false) ∧ true ≠ false :=
  ⟨fun _ => rfl, Bool.noConfusion⟩

/-- In general: unanimous agreement about an experience does not decide a fact
    about the world, when the senses do not separate the worlds. -/
theorem agreement_does_not_decide {W S M : Type} (obs : List (Observer W S M))
    {w₁ w₂ : W} (h : ∀ o ∈ obs, o.sense w₁ = o.sense w₂) :
    ∀ o ∈ obs, o.experience w₁ = o.experience w₂ :=
  fun o ho => sealed o (h o ho)

/-! ## C. The fill-in -/

/-- A model with a gap: `none` is the place that sends no signal; the brain
    fills it with a guess. -/
def fillIn {S M : Type} (base : S → M) (guess : M) : Option S → M
  | none => guess
  | some s => base s

/-- The gap, filled with a guess that matches a real reading, is
    indistinguishable from that reading. -/
theorem gap_invisible {S M : Type} (base : S → M) (s : S) :
    fillIn base (base s) none = fillIn base (base s) (some s) := rfl

/-! ## D. The telephone chain -/

/-- Once a link merges two inputs, every later link sees them as one. -/
theorem lost_stays_lost {A B C : Type} (f : A → B) (g : B → C) {a₁ a₂ : A}
    (h : f a₁ = f a₂) : g (f a₁) = g (f a₂) := by
  rw [h]

/-- Testimony is a further map on experience; it inherits every merge the
    senses made. -/
theorem testimony_inherits {W S M T : Type} (o : Observer W S M) (tell : M → T)
    {w₁ w₂ : W} (h : o.sense w₁ = o.sense w₂) :
    tell (o.experience w₁) = tell (o.experience w₂) := by
  rw [sealed o h]

/-- An AI reading testimony is one link further on; it inherits the same
    merges, and adds none back. -/
theorem ai_inherits {W S M T R : Type} (o : Observer W S M) (tell : M → T)
    (ai : T → R) {w₁ w₂ : W} (h : o.sense w₁ = o.sense w₂) :
    ai (tell (o.experience w₁)) = ai (tell (o.experience w₂)) := by
  rw [testimony_inherits o tell h]

/-! ## E. Repetition is not verification -/

/-- Where a claim came from. -/
inductive Source where
  | checked
  | told
  deriving DecidableEq, Repr

/-- A claim held with a source and a count of how often it has been heard. -/
structure Held where
  source : Source
  count : Nat
  deriving Repr

/-- Hearing it again: familiarity goes up, the source does not change. -/
def repeatOnce (c : Held) : Held := { c with count := c.count + 1 }

/-- Repeat `n` times. -/
def repeatN : Nat → Held → Held
  | 0, c => c
  | n + 1, c => repeatOnce (repeatN n c)

theorem repeatN_source (n : Nat) (c : Held) : (repeatN n c).source = c.source := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem repeatN_count (n : Nat) (c : Held) : (repeatN n c).count = c.count + n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [repeatN, repeatOnce, ih, Nat.add_assoc]

/-- A told claim, repeated any number of times, is still told: confidence
    rises, verification does not. -/
theorem repetition_not_verification (n : Nat) (c : Held) (h : c.source = .told) :
    (repeatN n c).source ≠ .checked ∧ (repeatN n c).count = c.count + n := by
  refine ⟨?_, repeatN_count n c⟩
  rw [repeatN_source, h]
  exact Source.noConfusion

/-! ## F. The loop: newer is not more accurate -/

/-- Run the perspective → expectation → action → new perspective cycle `n` times. -/
def loop {P : Type} (step : P → P) : Nat → P → P
  | 0, p => p
  | n + 1, p => step (loop step n p)

/-- A witness: truth at 0, a step that drifts by one each cycle. After `n`
    cycles the perspective sits `n` away from the truth, so each newer
    perspective is further off than the last. -/
theorem newer_not_better (n : Nat) : loop (· + 1) n 0 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [loop, ih]

end SealedRoom

/-! ## Axiom check — must show no `sorryAx` -/
#print axioms SealedRoom.sealed
#print axioms SealedRoom.no_inside_test
#print axioms SealedRoom.agreement_not_reality
#print axioms SealedRoom.agreement_does_not_decide
#print axioms SealedRoom.gap_invisible
#print axioms SealedRoom.lost_stays_lost
#print axioms SealedRoom.testimony_inherits
#print axioms SealedRoom.ai_inherits
#print axioms SealedRoom.repetition_not_verification
#print axioms SealedRoom.newer_not_better
