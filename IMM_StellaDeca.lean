import Mathlib

namespace IMM.StellaDeca

/-- Four Stella structures are the nodes of the displayed ring. -/
abbrev StellaNode := Fin 4

/-- The four ring connectors, one for each adjacent node pair. -/
abbrev RingConnector := Fin 4

/-- A connector is a deca-star, not a Stella node. -/
structure DecaConnector where
  id : RingConnector
deriving DecidableEq, Repr

-- Connectors form a finite type (one per `Fin 4` index), so they can be counted.
deriving instance Fintype for DecaConnector

/-- The node at the beginning of connector i. -/
def sourceNode (c : DecaConnector) : StellaNode := c.id

/-- The node at the end of connector i, cyclically around the four-node ring. -/
def targetNode (c : DecaConnector) : StellaNode :=
  ⟨(c.id.val + 1) % 4, Nat.mod_lt _ (by decide)⟩

/-- Incidence: a deca connector is incident to either endpoint Stella. -/
def Incident (c : DecaConnector) (n : StellaNode) : Prop :=
  n = sourceNode c ∨ n = targetNode c

instance (c : DecaConnector) (n : StellaNode) : Decidable (Incident c n) :=
  inferInstanceAs (Decidable (n = sourceNode c ∨ n = targetNode c))

/-- Each deca contains five tetrahedral spikes indexed cyclically. -/
abbrev SpikeIndex := Fin 5

/-- Spike positions cycle counterclockwise by one step around the shared edge.
The index is the discrete five-position cycle; geometric realization is separate. -/
def nextSpike (k : SpikeIndex) : SpikeIndex :=
  ⟨(k.val + 1) % 5, Nat.mod_lt _ (by decide)⟩

/-- Five-step cyclicity of the spike-index successor. -/
theorem nextSpike_cycle (k : SpikeIndex) :
    (nextSpike (nextSpike (nextSpike (nextSpike (nextSpike k))))) = k := by
  fin_cases k <;> rfl

/-- The user's spike parameter condition: p is congruent to 1 modulo 4. -/
def SpikeParameterCondition (p : ℕ) : Prop :=
  p % 4 = 1

/-- The condition is inhabited by the canonical parameter p = 1. -/
theorem spike_parameter_one :
    SpikeParameterCondition 1 := by
  norm_num [SpikeParameterCondition]

/-- A general incidence record for a deca connector and its two Stella endpoints. -/
structure RingIncidence where
  connector : DecaConnector
  leftNode : StellaNode
  rightNode : StellaNode
  left_incident : leftNode = sourceNode connector
  right_incident : rightNode = targetNode connector

/-- Every ring connector has an incidence record determined by its endpoints. -/
def incidenceOf (c : DecaConnector) : RingIncidence :=
  ⟨c, sourceNode c, targetNode c, rfl, rfl⟩

/-- The model's combinatorial hierarchy: Stella nodes, deca connectors,
and five tetrahedral spike positions per deca. -/
structure RingModel where
  nodeCount : Nat := 4
  connectorCount : Nat := 4
  spikesPerDeca : Nat := 5

/-- The displayed ring: a `RingModel` built from the default counts. -/
def displayedRing : RingModel := {}

theorem displayed_ring_counts :
    displayedRing.nodeCount = 4 ∧
    displayedRing.connectorCount = 4 ∧
    displayedRing.spikesPerDeca = 5 :=
  ⟨rfl, rfl, rfl⟩

/-- The declared counts match the actual index types, so they are not just labels. -/
theorem displayed_ring_counts_match_types :
    displayedRing.nodeCount = Fintype.card StellaNode ∧
    displayedRing.connectorCount = Fintype.card DecaConnector ∧
    displayedRing.spikesPerDeca = Fintype.card SpikeIndex := by
  refine ⟨by simp [displayedRing], ?_, by simp [displayedRing]⟩
  rw [Fintype.card_congr ⟨DecaConnector.id, DecaConnector.mk, fun _ => rfl, fun _ => rfl⟩]
  simp [displayedRing]

/-- The ring closes: the last connector returns to the first node. -/
theorem ring_closes : targetNode ⟨3⟩ = (0 : StellaNode) := rfl

/-- Every Stella node is incident to exactly two connectors: the one leaving it
and the one arriving at it. -/
theorem node_incident_to_two (n : StellaNode) :
    (Finset.univ.filter (fun c : DecaConnector => Incident c n)).card = 2 := by
  fin_cases n <;> decide

/-- The spike count itself satisfies the spike parameter condition: 5 ≡ 1 (mod 4). -/
theorem spike_parameter_five :
    SpikeParameterCondition displayedRing.spikesPerDeca := by
  unfold SpikeParameterCondition displayedRing
  rfl

end IMM.StellaDeca
