import Mathlib

/-!
# IMM Tetra–Octa Recursion and the Conjugate Stella

Exact integer coordinates (all doubled so midpoints stay integral):
* big tetrahedron A: cube corners with an even number of minus signs, scaled by 2;
* big tetrahedron B: the odd ones (A's polar opposite);
* octahedron core: (±2,0,0), (0,±2,0), (0,0,±2).

Proved:
* A and B have the same octahedron core: the 6 edge midpoints of A are exactly
  the core's 6 vertices, and the same holds for B;
* A = its 4 corner tetrahedra + the core: each corner piece is a regular
  tetrahedron at half scale, and the volumes add up exactly (64 + 64 = 128);
* the mirror z ↦ −z swaps A and B, fixes the core, and is an involution — the 3D
  counterpart of conjugation swapping 1 + i and 1 − i (also an involution);
* both recursion rules conserve volume: tetra → 4 tetra + 1 octa and
  octa → 6 octa + 8 tetra, each at half scale (volume ÷ 8).

The IMM reading of this (observer pair, temporal core) is a model choice, not a theorem.
-/

namespace IMM.TetraOctaRecursion

abbrev V3 := ℤ × ℤ × ℤ

def add (u v : V3) : V3 := (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
def sub (u v : V3) : V3 := (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)
def dist2 (u v : V3) : ℤ := let d := sub u v; d.1 ^ 2 + d.2.1 ^ 2 + d.2.2 ^ 2
/-- Midpoint; every pair used below has even coordinate sums. -/
def mid (u v : V3) : V3 := ((u.1 + v.1) / 2, (u.2.1 + v.2.1) / 2, (u.2.2 + v.2.2) / 2)
/-- Six times the volume of tetrahedron abcd (absolute determinant). -/
def sixVol (a b c d : V3) : ℤ :=
  let x := sub b a; let y := sub c a; let z := sub d a
  |x.1 * (y.2.1 * z.2.2 - y.2.2 * z.2.1) - x.2.1 * (y.1 * z.2.2 - y.2.2 * z.1)
    + x.2.2 * (y.1 * z.2.1 - y.2.1 * z.1)|

def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ pairs xs

def sameSet (l m : List V3) : Bool := l.all (· ∈ m) && m.all (· ∈ l) && l.length == m.length

def tetraA : List V3 := [(2, 2, 2), (2, -2, -2), (-2, 2, -2), (-2, -2, 2)]
def tetraB : List V3 := [(-2, -2, -2), (-2, 2, 2), (2, -2, 2), (2, 2, -2)]
def core : List V3 := [(2, 0, 0), (-2, 0, 0), (0, 2, 0), (0, -2, 0), (0, 0, 2), (0, 0, -2)]

def edgeMids (t : List V3) : List V3 := (pairs t).map (fun p => mid p.1 p.2)

/-! ## One shared core -/

theorem A_and_B_are_regular :
    (pairs tetraA).all (fun p => dist2 p.1 p.2 = 32) = true ∧
    (pairs tetraB).all (fun p => dist2 p.1 p.2 = 32) = true := by decide

theorem core_is_edge_midpoints_of_A : sameSet (edgeMids tetraA) core = true := by decide
theorem core_is_edge_midpoints_of_B : sameSet (edgeMids tetraB) core = true := by decide

theorem core_is_regular_octahedron :
    (pairs core).all (fun p => dist2 p.1 p.2 = 8 || dist2 p.1 p.2 = 16) = true ∧
    ((pairs core).filter (fun p => dist2 p.1 p.2 = 8)).length = 12 := by decide

/-! ## A = 4 corner tetrahedra + the core -/

/-- The corner tetrahedron of `t` at its vertex `v`: `v` and the midpoints of its three edges. -/
def corner (t : List V3) (v : V3) : List V3 := v :: (t.filter (· ≠ v)).map (mid v)

theorem corners_of_A_are_half_scale_regular :
    tetraA.all (fun v => (pairs (corner tetraA v)).all (fun p => dist2 p.1 p.2 = 8)) = true := by
  decide

theorem corners_of_A_sit_on_the_core :
    tetraA.all (fun v => (corner tetraA v).tail.all (· ∈ core)) = true := by decide

def sixVolList (l : List V3) : ℤ := sixVol (l.getD 0 default) (l.getD 1 default)
  (l.getD 2 default) (l.getD 3 default)

/-- The core cut into four pieces around its vertical axis. -/
def corePieces : List (List V3) :=
  [[(0,0,2),(0,0,-2),(2,0,0),(0,2,0)], [(0,0,2),(0,0,-2),(0,2,0),(-2,0,0)],
   [(0,0,2),(0,0,-2),(-2,0,0),(0,-2,0)], [(0,0,2),(0,0,-2),(0,-2,0),(2,0,0)]]

theorem volumes_add_up :
    sixVolList tetraA = 128 ∧
    tetraA.all (fun v => sixVolList (corner tetraA v) = 16) = true ∧
    (corePieces.map sixVolList).sum = 64 ∧
    4 * 16 + 64 = 128 := by decide

/-! ## The mirror is the 3D conjugation -/

def mirror (u : V3) : V3 := (u.1, u.2.1, -u.2.2)

theorem mirror_involution (u : V3) : mirror (mirror u) = u := by
  simp [mirror]

theorem mirror_swaps_A_and_B :
    sameSet (tetraA.map mirror) tetraB = true ∧ sameSet (tetraB.map mirror) tetraA = true := by
  decide

theorem mirror_fixes_core : sameSet (core.map mirror) core = true := by decide

/-- Conjugation on Gaussian pairs, written the same way: negate one coordinate. -/
def conjPair (z : ℤ × ℤ) : ℤ × ℤ := (z.1, -z.2)

theorem conj_involution (z : ℤ × ℤ) : conjPair (conjPair z) = z := by simp [conjPair]

theorem conj_swaps_one_plus_i : conjPair (1, 1) = (1, -1) ∧ conjPair (1, -1) = (1, 1) := by
  decide

/-- Both maps fix exactly what they "share": conjugation fixes the real axis, the
mirror fixes the plane z = 0, which contains four of the core's six vertices. -/
theorem fixed_sets :
    (∀ a : ℤ, conjPair (a, 0) = (a, 0)) ∧
    (core.filter (fun v => mirror v = v)).length = 4 := by
  refine ⟨fun a => by simp [conjPair], by decide⟩

/-! ## Both recursion rules conserve volume (half scale = volume ÷ 8) -/

/-- With `t` the volume of a tetrahedron, an octahedron of the same edge is `4 t`. -/
theorem tetra_rule_conserves_volume (t : ℚ) : 4 * (t / 8) + (4 * t) / 8 = t := by ring

theorem octa_rule_conserves_volume (t : ℚ) : 6 * ((4 * t) / 8) + 8 * (t / 8) = 4 * t := by
  ring

end IMM.TetraOctaRecursion
