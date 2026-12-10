import Mathlib

namespace IMM

/-
Formal scaffold for the user's observer-space / temporal-core geometry.
This encodes the proposed seven-way transition as model data, not as an
established physical law.
-/

structure ObserverSpace where
  stateId : Nat
  deriving DecidableEq, Repr

structure TemporalCore where
  coreId : Nat
  deriving DecidableEq, Repr

/-- Ordinary observer configuration with n indexed successor options. -/
structure OrdinaryConfiguration (n : Nat) where
  current : ObserverSpace
  temporalCore : TemporalCore
  nextOptions : Fin n → ObserverSpace

/-- An observer configuration after reflecting on and absorbing its time-core. -/
structure TemporalReflectiveConfiguration where
  current : ObserverSpace
  absorbedCore : TemporalCore
  nextOptions : Fin 7 → ObserverSpace

/-- Seven-option ordinary configuration, the case used by this model. -/
abbrev OrdinarySeven := OrdinaryConfiguration 7

/-- Temporal reflection absorbs the core while retaining seven successor slots. -/
def reflectOnTime (cfg : OrdinarySeven) : TemporalReflectiveConfiguration where
  current := cfg.current
  absorbedCore := cfg.temporalCore
  nextOptions := cfg.nextOptions

theorem reflectOnTime_current (cfg : OrdinarySeven) :
    (reflectOnTime cfg).current = cfg.current := by
  rfl

theorem reflectOnTime_absorbs_core (cfg : OrdinarySeven) :
    (reflectOnTime cfg).absorbedCore = cfg.temporalCore := by
  rfl

theorem reflected_successor_slots : Fintype.card (Fin 7) = 7 := by
  rfl

/-- External and internal observer perspectives represented as a pair. -/
structure ObserverPair where
  external : ObserverSpace
  internal : ObserverSpace

/-- Geometric core: two perspectives, a temporal core, and seven possible next spaces. -/
structure GeometricObserverCore where
  perspectives : ObserverPair
  temporal : TemporalCore
  ordinaryOptions : Fin 7 → ObserverSpace

def reflectGeometricCore (g : GeometricObserverCore) :
    TemporalReflectiveConfiguration where
  current := g.perspectives.external
  absorbedCore := g.temporal
  nextOptions := g.ordinaryOptions

theorem reflectGeometricCore_external (g : GeometricObserverCore) :
    (reflectGeometricCore g).current = g.perspectives.external := by
  rfl

theorem reflectGeometricCore_absorbs_temporal (g : GeometricObserverCore) :
    (reflectGeometricCore g).absorbedCore = g.temporal := by
  rfl

/-- Gaussian-integer trace and norm for z = a + b i. -/
structure GaussianPair where
  re : Int
  im : Int
  deriving DecidableEq, Repr

def gaussianTrace (z : GaussianPair) : Int := 2 * z.re
def gaussianNorm (z : GaussianPair) : Int := z.re * z.re + z.im * z.im

def edge_i : GaussianPair := ⟨0, 1⟩
def edge_one_plus_i : GaussianPair := ⟨1, 1⟩
def edge_two_plus_i : GaussianPair := ⟨2, 1⟩

theorem trace_i : gaussianTrace edge_i = 0 := by
  norm_num [gaussianTrace, edge_i]

theorem norm_i : gaussianNorm edge_i = 1 := by
  norm_num [gaussianNorm, edge_i]

theorem trace_one_plus_i : gaussianTrace edge_one_plus_i = 2 := by
  norm_num [gaussianTrace, edge_one_plus_i]

theorem norm_one_plus_i : gaussianNorm edge_one_plus_i = 2 := by
  norm_num [gaussianNorm, edge_one_plus_i]

theorem trace_two_plus_i : gaussianTrace edge_two_plus_i = 4 := by
  norm_num [gaussianTrace, edge_two_plus_i]

theorem norm_two_plus_i : gaussianNorm edge_two_plus_i = 5 := by
  norm_num [gaussianNorm, edge_two_plus_i]

/-!
## Companion results (Claude, 2026-12-09)

Two facts about the reflection maps above, proved rather than assumed:
1. `reflectOnTime` loses nothing: it is a bijection, undone exactly by
   `unreflectOnTime`. In this model "absorbing the core" is a relabelling.
2. `reflectGeometricCore` does lose information: it forgets the internal
   perspective, so two cores that differ only there reflect to the same thing.
-/

/-- The inverse of `reflectOnTime`: put the absorbed core back. -/
def unreflectOnTime (r : TemporalReflectiveConfiguration) : OrdinarySeven where
  current := r.current
  temporalCore := r.absorbedCore
  nextOptions := r.nextOptions

theorem unreflect_reflect (cfg : OrdinarySeven) :
    unreflectOnTime (reflectOnTime cfg) = cfg := by
  cases cfg; rfl

theorem reflect_unreflect (r : TemporalReflectiveConfiguration) :
    reflectOnTime (unreflectOnTime r) = r := by
  cases r; rfl

/-- Reflection on time is an exact correspondence: nothing is lost or added. -/
def reflectOnTimeEquiv : OrdinarySeven ≃ TemporalReflectiveConfiguration where
  toFun := reflectOnTime
  invFun := unreflectOnTime
  left_inv := unreflect_reflect
  right_inv := reflect_unreflect

theorem reflectOnTime_injective : Function.Injective reflectOnTime :=
  reflectOnTimeEquiv.injective

theorem reflectOnTime_surjective : Function.Surjective reflectOnTime :=
  reflectOnTimeEquiv.surjective

/-- Exactly what geometric reflection keeps: two cores reflect to the same
configuration iff they agree on the external view, the temporal core and the
seven options. The internal view plays no part. -/
theorem reflectGeometricCore_eq_iff (g h : GeometricObserverCore) :
    reflectGeometricCore g = reflectGeometricCore h ↔
      g.perspectives.external = h.perspectives.external ∧
      g.temporal = h.temporal ∧ g.ordinaryOptions = h.ordinaryOptions := by
  constructor
  · intro e
    exact ⟨congrArg TemporalReflectiveConfiguration.current e,
      congrArg TemporalReflectiveConfiguration.absorbedCore e,
      congrArg TemporalReflectiveConfiguration.nextOptions e⟩
  · rintro ⟨h1, h2, h3⟩
    simp only [reflectGeometricCore, h1, h2, h3]

/-- Changing only the internal perspective does not change the reflection. -/
theorem reflectGeometricCore_ignores_internal (g : GeometricObserverCore)
    (s : ObserverSpace) :
    reflectGeometricCore
        { g with perspectives := { g.perspectives with internal := s } } =
      reflectGeometricCore g := by
  rfl

/-- Geometric reflection is not injective: the internal view is lost. -/
theorem reflectGeometricCore_not_injective :
    ¬ Function.Injective reflectGeometricCore := by
  intro hinj
  let g : GeometricObserverCore :=
    ⟨⟨⟨0⟩, ⟨0⟩⟩, ⟨0⟩, fun _ => ⟨0⟩⟩
  let g' : GeometricObserverCore :=
    ⟨⟨⟨0⟩, ⟨1⟩⟩, ⟨0⟩, fun _ => ⟨0⟩⟩
  have h : g = g' := hinj rfl
  have : (0 : Nat) = 1 :=
    congrArg (fun x : GeometricObserverCore => x.perspectives.internal.stateId) h
  exact absurd this (by decide)

end IMM
