/-
  Interpretation.lean — "each word is an assumption", run through Lean.
  For Travis Bergen, 2026-12-04. Follows SealedRoom.lean (2026-11-19).
  Core Lean only (no Mathlib), checked on Lean 4.36.0.

  THE PICTURE: a speaker sends words; a listener reads them through a
  dictionary, a map from words to meanings that the listener holds and
  never fully states. Different listeners hold different dictionaries.
  A record is what survives when a population of perspectives is retold.

  DEFINITIONS (fixed once, used the same way throughout)
  * dictionary  — a map `W → M` from words to meanings.
  * reading     — a message (a list of words) read word by word through
                  a dictionary.
  * belief set  — a list of (word, meaning) pairs a listener assumes.
  * record      — the perspectives that were retold: a filter of the
                  population.

  WHAT THIS FILE PROVES
  A. Same words, different dictionaries: if two listeners differ on one
     word, they read the same message differently.
  B. Agreement on tested words does not fix the rest: for any finite set
     of words two listeners checked and agreed on, a dictionary exists that
     agrees on all of them and differs on a word nobody checked.
  C. What does force agreement: agreeing on every word of the message
     (the repair loop), or sharing one definition (Lean's own mechanism).
  D. Contradicting beliefs: a belief set that gives one word two different
     meanings is honoured by no dictionary at all.
  E. The record is not the population: a record can be unanimous, and
     wrong, while the correct perspective sits in the part that was not
     retold.
  F. Dropped stays dropped: a perspective left out of one retelling is
     absent from every later retelling of that record.

  FENCE
  * Everything here is logic about the picture. It holds for any types
    and maps put in the slots. None of it is a fact about history,
    language, brains, or any particular consensus.
  * E shows only that recorded unanimity does not DECIDE correctness. It
    does not show that any actual consensus is wrong, and it does not
    show that unrecorded perspectives are right.
  * NOT in Lean, and not claimed here: Plato, Locke, Craig, Hume, Quine,
    Wittgenstein, and the history of how verification practices arose.
    Those are sources to be read, not theorems.
  * The reading of these theorems as "we hallucinate a narrative
    consensus" is Travis's. The file certifies only the logic.
  * No `sorry`, no extra axioms. Check with `#print axioms` at the bottom.
-/

namespace Interpretation

/-! ## A. Same words, different dictionaries -/

/-- Read a message word by word through a dictionary. -/
def read {W M : Type} (d : W → M) (msg : List W) : List M := msg.map d

/-- Two listeners who differ on one word read that word differently,
    wherever it appears. -/
theorem differ_on_word {W M : Type} (d₁ d₂ : W → M) (w : W)
    (h : d₁ w ≠ d₂ w) : read d₁ [w] ≠ read d₂ [w] := by
  intro he
  apply h
  simp only [read, List.map] at he
  injection he

/-- A concrete witness: one word, "yes" read as agreement by one listener
    and as "I heard you" by the other. -/
inductive Meaning where
  | agree
  | heard
  deriving DecidableEq, Repr

def listener₁ : Unit → Meaning := fun _ => .agree
def listener₂ : Unit → Meaning := fun _ => .heard

theorem same_word_two_meanings : read listener₁ [()] ≠ read listener₂ [()] := by
  decide

/-! ## B. Agreement on tested words does not fix the rest -/

/-- Change one word's meaning and leave the rest alone. -/
def reassign {W M : Type} [DecidableEq W] (d : W → M) (u : W) (m : M) : W → M :=
  fun w => if w = u then m else d w

/-- For any finite list of words that were checked, and any word `u`
    that was not, there is a dictionary that agrees on every checked word
    and differs on `u`. Finite checking never pins the whole dictionary. -/
theorem tested_does_not_fix_untested {W M : Type} [DecidableEq W]
    (d : W → M) (tested : List W) (u : W) (hu : u ∉ tested)
    (m : M) (hm : m ≠ d u) :
    (∀ w ∈ tested, reassign d u m w = d w) ∧ reassign d u m u ≠ d u := by
  refine ⟨?_, ?_⟩
  · intro w hw
    have hne : w ≠ u := by
      intro he; subst he; exact hu hw
    simp [reassign, hne]
  · simp [reassign]; exact hm

/-! ## C. What does force agreement -/

/-- The repair loop: if two listeners agree on every word that actually
    occurs in the message, they read the message the same way, whatever
    they think about every other word. -/
theorem agree_on_used_words {W M : Type} (d₁ d₂ : W → M) (msg : List W)
    (h : ∀ w ∈ msg, d₁ w = d₂ w) : read d₁ msg = read d₂ msg := by
  induction msg with
  | nil => rfl
  | cons w ws ih =>
    simp only [read, List.map] at *
    rw [h w (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- A shared definition: if both listeners use the same dictionary, every
    message reads the same. This is how Lean removes interpretation: a word
    means exactly its `def`, and everyone reads the same `def`. -/
theorem shared_definition {W M : Type} (d₁ d₂ : W → M) (h : d₁ = d₂)
    (msg : List W) : read d₁ msg = read d₂ msg := by
  rw [h]

/-! ## D. Contradicting beliefs -/

/-- A dictionary honours a belief set when it gives every listed word its
    listed meaning. -/
def honours {W M : Type} (d : W → M) (beliefs : List (W × M)) : Prop :=
  ∀ p ∈ beliefs, d p.1 = p.2

/-- A belief set that gives one word two different meanings is honoured by
    no dictionary: no single way of reading makes all of it true. -/
theorem contradiction_unhonourable {W M : Type} (beliefs : List (W × M))
    (w : W) (m₁ m₂ : M) (h₁ : (w, m₁) ∈ beliefs) (h₂ : (w, m₂) ∈ beliefs)
    (hne : m₁ ≠ m₂) : ∀ d : W → M, ¬ honours d beliefs := by
  intro d hd
  have e₁ : d w = m₁ := hd _ h₁
  have e₂ : d w = m₂ := hd _ h₂
  exact hne (e₁.symm.trans e₂)

/-! ## E. The record is not the population -/

/-- The record: the perspectives that were retold. -/
def record {P : Type} (retold : P → Bool) (population : List P) : List P :=
  population.filter retold

/-- A witness. The world's answer is `true`. Two perspectives exist,
    `false` and `true`. Only `false` is retold. The record is unanimous,
    every recorded perspective is wrong, and the correct one is in the
    part that was not retold. -/
theorem unanimous_record_can_be_wrong :
    let world := true
    let population := [false, true]
    let rec_ := record (fun p => !p) population
    (∀ p ∈ rec_, p = false) ∧ (∀ p ∈ rec_, p ≠ world) ∧
      (∃ p ∈ population, p ∉ rec_ ∧ p = world) := by
  decide

/-- In general: whatever is true of a perspective is true of it whether or
    not it was retold. The record changes which perspectives are seen,
    never which are correct. -/
theorem correctness_ignores_record {P : Type} (correct : P → Prop)
    (retold : P → Bool) (population : List P) (p : P) (hp : p ∈ population)
    (hc : correct p) : correct p ∧ (p ∈ record retold population ∨ retold p = false) := by
  refine ⟨hc, ?_⟩
  cases hr : retold p with
  | false => exact Or.inr rfl
  | true => exact Or.inl (List.mem_filter.mpr ⟨hp, hr⟩)

/-! ## F. Dropped stays dropped -/

/-- A perspective left out of one retelling is absent from any later
    retelling of that record, by any rule. Generations can only drop. -/
theorem dropped_stays_dropped {P : Type} (f g : P → Bool) (population : List P)
    (p : P) (h : p ∉ record f population) :
    p ∉ record g (record f population) := by
  intro hp
  exact h (List.mem_filter.mp hp).1

/-- Iterated: after any number of retellings, a dropped perspective is
    still absent. -/
def retell {P : Type} (gens : List (P → Bool)) (population : List P) : List P :=
  gens.foldl (fun acc g => record g acc) population

theorem retell_sublist {P : Type} (gens : List (P → Bool)) (population : List P)
    (p : P) (hp : p ∈ retell gens population) : p ∈ population := by
  induction gens generalizing population with
  | nil => exact hp
  | cons g gs ih =>
    have h1 := ih (record g population) hp
    exact (List.mem_filter.mp h1).1

theorem dropped_stays_dropped_forever {P : Type} (f : P → Bool)
    (gens : List (P → Bool)) (population : List P) (p : P)
    (h : p ∉ record f population) :
    p ∉ retell gens (record f population) := by
  intro hp
  exact h (retell_sublist gens _ p hp)

end Interpretation

/-! ## Axiom check — must show no `sorryAx` -/
#print axioms Interpretation.differ_on_word
#print axioms Interpretation.same_word_two_meanings
#print axioms Interpretation.tested_does_not_fix_untested
#print axioms Interpretation.agree_on_used_words
#print axioms Interpretation.shared_definition
#print axioms Interpretation.contradiction_unhonourable
#print axioms Interpretation.unanimous_record_can_be_wrong
#print axioms Interpretation.correctness_ignores_record
#print axioms Interpretation.dropped_stays_dropped
#print axioms Interpretation.dropped_stays_dropped_forever
