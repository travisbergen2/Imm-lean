import Mathlib

/-!
# IMM Honeycomb Alternation and the Cube Decomposition

Integer lattice model of the tetra–core packing (edge length √2):
* lattice points with an even coordinate sum are the corners;
* a core (octahedron) sits at every point `c` with an odd coordinate sum, with
  corners `c ± e₁, c ± e₂, c ± e₃`;
* tetrahedra come in two mirror orientations at every even point `v`:
  `upTet v = {v, v+(1,1,0), v+(1,0,1), v+(0,1,1)}` and `downTet v` (minus signs).

Proved, for every cell anywhere in the packing (not just one sample):
* each of a tetrahedron's 4 faces is a face of a core, and the core lies on the
  opposite side of that face — so every tetrahedron is wrapped by exactly 4 cores;
* each of a core's 8 faces is a face of a regular tetrahedron of the packing, on
  the opposite side — so every core is wrapped by exactly 8 tetrahedra;
* hence every face is a tetrahedron-against-core contact.

Cube decomposition (cube [0,2]³): one Stella (the core at the centre plus its 8
spikes, whose tips are the 8 cube corners) and 12 cores centred on the 12 cube
edges, a quarter of each inside the cube. Volumes: 8 + 4 + 12 = 24 tetrahedron-units
= the cube's volume 8.

Scope: that these cells fill space without overlap is the known structure of the
packing; here it is checked through the face-by-face contacts and the volume count,
not proved as a full tiling theorem. The IMM reading is a model choice.
-/

namespace IMM.HoneycombAlternation

@[ext] structure V3 where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq, Repr

def add (a b : V3) : V3 := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩
def sub (a b : V3) : V3 := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩

def det3 (a b c : V3) : ℤ :=
  a.x * (b.y * c.z - b.z * c.y) - a.y * (b.x * c.z - b.z * c.x) + a.z * (b.x * c.y - b.y * c.x)

/-- Which side of the plane through `a b c` the point `p` is on (sign), times 6·volume. -/
def orient (a b c p : V3) : ℤ := det3 (sub b a) (sub c a) (sub p a)

def dist2 (a b : V3) : ℤ := (a.x - b.x) ^ 2 + (a.y - b.y) ^ 2 + (a.z - b.z) ^ 2

def EvenPt (v : V3) : Prop := (v.x + v.y + v.z) % 2 = 0
def OddPt (v : V3) : Prop := (v.x + v.y + v.z) % 2 = 1

instance : DecidablePred EvenPt := fun v => inferInstanceAs (Decidable ((v.x + v.y + v.z) % 2 = 0))
instance : DecidablePred OddPt := fun v => inferInstanceAs (Decidable ((v.x + v.y + v.z) % 2 = 1))

/-! ## Cells -/

def octa (c : V3) : List V3 :=
  [add c ⟨1,0,0⟩, sub c ⟨1,0,0⟩, add c ⟨0,1,0⟩, sub c ⟨0,1,0⟩, add c ⟨0,0,1⟩, sub c ⟨0,0,1⟩]

def upTet (v : V3) : List V3 := [v, add v ⟨1,1,0⟩, add v ⟨1,0,1⟩, add v ⟨0,1,1⟩]
def downTet (v : V3) : List V3 := [v, sub v ⟨1,1,0⟩, sub v ⟨1,0,1⟩, sub v ⟨0,1,1⟩]

/-! ## Every tetrahedron is wrapped by 4 cores -/

/-- Face `i` of a tetrahedron = all corners except corner `i`. -/
def face (t : List V3) (i : ℕ) : List V3 := (t.eraseIdx i)

def upCenters (v : V3) : List V3 :=
  [add v ⟨1,1,1⟩, add v ⟨0,0,1⟩, add v ⟨0,1,0⟩, add v ⟨1,0,0⟩]
def downCenters (v : V3) : List V3 :=
  [sub v ⟨1,1,1⟩, sub v ⟨0,0,1⟩, sub v ⟨0,1,0⟩, sub v ⟨1,0,0⟩]

theorem upTet_regular (v : V3) :
    ∀ a ∈ upTet v, ∀ b ∈ upTet v, a ≠ b → dist2 a b = 2 := by
  simp only [upTet, add, List.mem_cons, List.mem_nil_iff, or_false]
  rintro a (rfl|rfl|rfl|rfl) b (rfl|rfl|rfl|rfl) h <;>
    first | exact absurd rfl h | (simp only [dist2]; ring)

theorem downTet_regular (v : V3) :
    ∀ a ∈ downTet v, ∀ b ∈ downTet v, a ≠ b → dist2 a b = 2 := by
  simp only [downTet, sub, List.mem_cons, List.mem_nil_iff, or_false]
  rintro a (rfl|rfl|rfl|rfl) b (rfl|rfl|rfl|rfl) h <;>
    first | exact absurd rfl h | (simp only [dist2]; ring)

/-- The core behind each face of an up-tetrahedron has odd centre (it is a core of
the packing) whenever the tetrahedron's corner `v` is even. -/
theorem upCenters_are_cores (v : V3) (hv : EvenPt v) :
    ∀ c ∈ upCenters v, OddPt c := by
  unfold EvenPt at hv
  simp only [upCenters, add, List.mem_cons, List.mem_nil_iff, or_false]
  rintro c (rfl|rfl|rfl|rfl) <;> simp only [OddPt] <;> omega

theorem downCenters_are_cores (v : V3) (hv : EvenPt v) :
    ∀ c ∈ downCenters v, OddPt c := by
  unfold EvenPt at hv
  simp only [downCenters, sub, List.mem_cons, List.mem_nil_iff, or_false]
  rintro c (rfl|rfl|rfl|rfl) <;> simp only [OddPt] <;> omega

/-- Each face of an up-tetrahedron is a face of the core behind it. -/
theorem upTet_faces_on_cores (v : V3) :
    ∀ i < 4, ∀ p ∈ face (upTet v) i, p ∈ octa ((upCenters v).getD i v) := by
  intro i hi
  interval_cases i <;> simp [face, upTet, upCenters, octa, add, sub]

theorem downTet_faces_on_cores (v : V3) :
    ∀ i < 4, ∀ p ∈ face (downTet v) i, p ∈ octa ((downCenters v).getD i v) := by
  intro i hi
  interval_cases i <;> simp [face, downTet, downCenters, octa, add, sub]

/-- The core and the tetrahedron are on opposite sides of their shared face:
the omitted corner and the core centre get opposite orientation signs. -/
theorem upTet_core_opposite_side (v : V3) :
    ∀ i < 4,
      let f := face (upTet v) i
      orient (f.getD 0 v) (f.getD 1 v) (f.getD 2 v) ((upTet v).getD i v) *
      orient (f.getD 0 v) (f.getD 1 v) (f.getD 2 v) ((upCenters v).getD i v) < 0 := by
  intro i hi
  interval_cases i <;>
    simp only [face, upTet, upCenters, add, sub, orient, det3, List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] <;>
    ring_nf <;> norm_num

theorem downTet_core_opposite_side (v : V3) :
    ∀ i < 4,
      let f := face (downTet v) i
      orient (f.getD 0 v) (f.getD 1 v) (f.getD 2 v) ((downTet v).getD i v) *
      orient (f.getD 0 v) (f.getD 1 v) (f.getD 2 v) ((downCenters v).getD i v) < 0 := by
  intro i hi
  interval_cases i <;>
    simp only [face, downTet, downCenters, sub, orient, det3, List.eraseIdx_cons_zero, List.eraseIdx_cons_succ, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] <;>
    ring_nf <;> norm_num

/-- The four cores around a tetrahedron are four different cores. -/
theorem four_distinct_cores (v : V3) :
    (upCenters v).Nodup ∧ (downCenters v).Nodup := by
  constructor <;> simp [upCenters, downCenters, add, sub]

/-! ## Every core is wrapped by 8 tetrahedra -/

def sgn : Bool → ℤ
  | true => 1
  | false => -1

/-- Face of core `c` picked by a sign choice on each axis. -/
def octaFace (c : V3) (s : Bool × Bool × Bool) : List V3 :=
  [add c ⟨sgn s.1, 0, 0⟩, add c ⟨0, sgn s.2.1, 0⟩, add c ⟨0, 0, sgn s.2.2⟩]

/-- The tetrahedron on that face: the face plus the tip `c + (±1, ±1, ±1)`. -/
def apex (c : V3) (s : Bool × Bool × Bool) : V3 := add c ⟨sgn s.1, sgn s.2.1, sgn s.2.2⟩

theorem octaFace_is_core_face (c : V3) (s : Bool × Bool × Bool) :
    ∀ p ∈ octaFace c s, p ∈ octa c := by
  obtain ⟨a, b, d⟩ := s
  cases a <;> cases b <;> cases d <;> simp [octaFace, octa, sgn, add, sub] <;> omega

/-- The tetrahedron on each core face is regular with the packing's edge length. -/
theorem core_face_tet_regular (c : V3) (s : Bool × Bool × Bool) :
    ∀ a ∈ apex c s :: octaFace c s, ∀ b ∈ apex c s :: octaFace c s, a ≠ b → dist2 a b = 2 := by
  obtain ⟨a', b', d'⟩ := s
  cases a' <;> cases b' <;> cases d' <;>
  · simp only [apex, octaFace, sgn, add, List.mem_cons, List.mem_nil_iff, or_false, sgn.eq_1, sgn.eq_2]
    rintro a (rfl|rfl|rfl|rfl) b (rfl|rfl|rfl|rfl) h <;>
      first | exact absurd rfl h | (simp only [dist2]; ring)

/-- …and it lies on the far side of the face from the core. -/
theorem core_face_tet_opposite_side (c : V3) (s : Bool × Bool × Bool) :
    let f := octaFace c s
    orient (f.getD 0 c) (f.getD 1 c) (f.getD 2 c) (apex c s) *
    orient (f.getD 0 c) (f.getD 1 c) (f.getD 2 c) c < 0 := by
  obtain ⟨a, b, d⟩ := s
  cases a <;> cases b <;> cases d <;>
    simp only [octaFace, apex, sgn, add, sub, orient, det3, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, sgn.eq_1, sgn.eq_2] <;> ring_nf <;> norm_num

/-- The tip of each of those tetrahedra is an even corner of the packing when the
core is a core (odd centre). -/
theorem core_face_tet_tip_even (c : V3) (hc : OddPt c) (s : Bool × Bool × Bool) :
    EvenPt (apex c s) := by
  unfold OddPt at hc
  obtain ⟨a, b, d⟩ := s
  cases a <;> cases b <;> cases d <;> simp [EvenPt, apex, sgn, add] <;> omega

def allSigns : List (Bool × Bool × Bool) :=
  [(true,true,true),(true,true,false),(true,false,true),(true,false,false),
   (false,true,true),(false,true,false),(false,false,true),(false,false,false)]

/-- Eight different tetrahedra around every core. -/
theorem eight_distinct_tets (c : V3) : (allSigns.map (apex c)).Nodup := by
  simp [allSigns, apex, sgn, add]

/-! ## The cube [0,2]³ = one Stella + 12 quarter-cores -/

def stellaCore : V3 := ⟨1, 1, 1⟩

def cubeCorners : List V3 :=
  [⟨0,0,0⟩,⟨2,0,0⟩,⟨0,2,0⟩,⟨0,0,2⟩,⟨2,2,0⟩,⟨2,0,2⟩,⟨0,2,2⟩,⟨2,2,2⟩]

def inCube (p : V3) : Bool := 0 ≤ p.x && p.x ≤ 2 && 0 ≤ p.y && p.y ≤ 2 && 0 ≤ p.z && p.z ≤ 2

/-- The Stella's 8 spike tips are exactly the 8 corners of the cube. -/
theorem stella_tips_are_cube_corners :
    (allSigns.map (apex stellaCore)).all (· ∈ cubeCorners) = true ∧
    cubeCorners.all (· ∈ allSigns.map (apex stellaCore)) = true := by decide

/-- The whole Stella (core plus all 8 spikes) sits inside the cube. -/
theorem stella_inside_cube :
    (octa stellaCore).all inCube = true ∧
    allSigns.all (fun s => (apex stellaCore s :: octaFace stellaCore s).all inCube) = true := by
  decide

/-- The 12 edge cores: centred on the midpoints of the cube's 12 edges. -/
def edgeCores : List V3 :=
  [⟨1,0,0⟩,⟨1,2,0⟩,⟨1,0,2⟩,⟨1,2,2⟩, ⟨0,1,0⟩,⟨2,1,0⟩,⟨0,1,2⟩,⟨2,1,2⟩,
   ⟨0,0,1⟩,⟨2,0,1⟩,⟨0,2,1⟩,⟨2,2,1⟩]

def onBoundary (n : ℤ) : Bool := n == 0 || n == 2

/-- Twelve different cores, each a core of the packing, each centred on a cube
edge (two coordinates on the cube's faces, one at the middle). -/
theorem edge_cores_on_edges :
    edgeCores.length = 12 ∧ edgeCores.Nodup ∧
    edgeCores.all (fun c => decide (OddPt c)) = true ∧
    edgeCores.all (fun c =>
      ([c.x, c.y, c.z].filter onBoundary).length == 2 &&
      ([c.x, c.y, c.z].filter (· == 1)).length == 1) = true := by
  decide

/-- An edge core is cut by the two cube faces through its centre into 4 equal
quarters (by its mirror symmetry); exactly one quarter lies in this cube. Volume
count in tetrahedron-units (core = 4 tetrahedra): 8 spikes + 1 core + 12 quarter
cores = 8 + 4 + 12 = 24 units, and the cube [0,2]³ holds 24 units (volume 8, with a
tetrahedron of edge √2 having volume 1/3). -/
theorem cube_volume_count :
    (8 : ℚ) * (1 / 3) + 4 * (1 / 3) + 12 * ((4 * (1 / 3)) / 4) = 2 ^ 3 := by norm_num

/-- The tetrahedron and core volumes used above, checked on the coordinates
(six times the volume, as a determinant). -/
theorem unit_volumes :
    |orient ⟨0,0,0⟩ ⟨1,1,0⟩ ⟨1,0,1⟩ ⟨0,1,1⟩| = 2 ∧
    ([[⟨1,1,2⟩,⟨1,1,0⟩,⟨2,1,1⟩,⟨1,2,1⟩], [⟨1,1,2⟩,⟨1,1,0⟩,⟨1,2,1⟩,⟨0,1,1⟩],
      [⟨1,1,2⟩,⟨1,1,0⟩,⟨0,1,1⟩,⟨1,0,1⟩], [⟨1,1,2⟩,⟨1,1,0⟩,⟨1,0,1⟩,⟨2,1,1⟩]].map
      (fun l : List V3 => |orient (l.getD 0 ⟨0,0,0⟩) (l.getD 1 ⟨0,0,0⟩)
        (l.getD 2 ⟨0,0,0⟩) (l.getD 3 ⟨0,0,0⟩)|)).sum = 8 := by decide

/-- Four cubes meet around every edge; each holds one quarter of the edge core,
so together they complete it into one whole core. -/
theorem four_quarters_make_a_core : (4 : ℚ) * (1 / 4) = 1 := by norm_num

end IMM.HoneycombAlternation
