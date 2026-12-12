import Protect4.Matching

/-! Coordinate formulas for the tetrahedral sphericity and its six-point average. -/

namespace Protect4

/-- Squared Euclidean length. -/
def Vec3.normSq (a : Vec3) : ℝ := a.x ^ 2 + a.y ^ 2 + a.z ^ 2

def Vec3.dot (a b : Vec3) : ℝ := a.x * b.x + a.y * b.y + a.z * b.z

def Vec3.cross (a b : Vec3) : Vec3 :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩

instance : Neg Vec3 where
  neg a := ⟨-a.x, -a.y, -a.z⟩

/-- Twice the area of a triangular face. -/
noncomputable def faceDoubleArea (a b c : Vec3) : ℝ :=
  Real.sqrt (((b - a).cross (c - a)).normSq)

/-- Twice the sum of the four triangular face areas. -/
noncomputable def tetDoubleArea (a b c d : Vec3) : ℝ :=
  faceDoubleArea a b c + faceDoubleArea a b d +
    faceDoubleArea a c d + faceDoubleArea b c d

/-- Tetrahedral sphericity divided by `8π`. Real division assigns zero to
an entirely collapsed tetrahedron. In all degenerate cases the determinant vanishes. -/
noncomputable def tetScore (a b c d : Vec3) : ℝ :=
  tetDet a b c d ^ 2 / tetDoubleArea a b c d ^ 3

/-- Each four-element subset represented by its increasing tuple of labels. -/
def fourLabels : Finset (Fin 6 × Fin 6 × Fin 6 × Fin 6) :=
  Finset.univ.filter (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2)

noncomputable def sixScore (x : Fin 6 → Vec3) : ℝ :=
  ∑ t ∈ fourLabels, tetScore (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2)

/-- Mean sphericity of the fifteen tetrahedra. -/
noncomputable def meanSphericity (x : Fin 6 → Vec3) : ℝ :=
  (8 * Real.pi / 15) * sixScore x

/-- The six labelled vertices come from three mutually orthogonal unit axes. -/
def IsOctahedron (x : Fin 6 → Vec3) : Prop :=
  ∃ (u v w : Vec3) (σ : Equiv.Perm (Fin 6)),
    u.normSq = 1 ∧ v.normSq = 1 ∧ w.normSq = 1 ∧
    u.dot v = 0 ∧ u.dot w = 0 ∧ v.dot w = 0 ∧
    ∀ i, x (σ i) = (![u, -u, v, -v, w, -w] : Fin 6 → Vec3) i

/-- The six-point conjecture, including the equality classification. -/
def Protect4Conjecture : Prop :=
  ∀ x : Fin 6 → Vec3, (∀ i, (x i).normSq = 1) →
    meanSphericity x ≤ 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) ∧
    (meanSphericity x = 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) ↔ IsOctahedron x)

lemma tetScore_eq_zero_of_tetDet_eq_zero {a b c d : Vec3} (h : tetDet a b c d = 0) :
    tetScore a b c d = 0 := by
  simp [tetScore, h]

lemma mem_fourLabels (t : Fin 6 × Fin 6 × Fin 6 × Fin 6) :
    t ∈ fourLabels ↔ t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2 := by
  simp [fourLabels]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
-- The kernel enumerates all four-tuples of labels to verify the finite list.
lemma fourLabels_eq : fourLabels =
    {(0,1,2,3), (0,1,2,4), (0,1,2,5), (0,1,3,4), (0,1,3,5),
     (0,1,4,5), (0,2,3,4), (0,2,3,5), (0,2,4,5), (0,3,4,5),
     (1,2,3,4), (1,2,3,5), (1,2,4,5), (1,3,4,5), (2,3,4,5)} := by
  decide +kernel

end Protect4
