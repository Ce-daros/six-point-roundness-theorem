import Protect4.Sphericity

/-! Explicit determinant checks for the six vertices of the regular octahedron.
The determinant convention is six times the oriented tetrahedron volume.
-/

namespace Protect4

def e₁ : Vec3 := ⟨1, 0, 0⟩
def e₂ : Vec3 := ⟨0, 1, 0⟩
def e₃ : Vec3 := ⟨0, 0, 1⟩
def ne₁ : Vec3 := ⟨-1, 0, 0⟩
def ne₂ : Vec3 := ⟨0, -1, 0⟩
def ne₃ : Vec3 := ⟨0, 0, -1⟩

theorem octahedron_representative_tetDet :
    tetDet e₁ ne₁ e₂ e₃ = -2 := by
  norm_num [tetDet, det3, e₁, e₂, e₃, ne₁, ne₂, ne₃,
    sub_x, sub_y, sub_z]

theorem octahedron_degenerate_tetDet :
    tetDet e₁ ne₁ e₂ ne₂ = 0 := by
  norm_num [tetDet, det3, e₁, e₂, e₃, ne₁, ne₂, ne₃,
    sub_x, sub_y, sub_z]

theorem octahedron_tetra_sq_sum :
    tetraSqSum e₁ ne₁ e₂ ne₂ e₃ ne₃ = 48 := by
  norm_num [tetraSqSum, tetDet, det3, e₁, e₂, e₃, ne₁, ne₂, ne₃,
    sub_x, sub_y, sub_z]

theorem octahedron_matching_sq_sum :
    matchingSqSum e₁ ne₁ e₂ ne₂ e₃ ne₃ = 96 := by
  rw [matchingSqSum_eq_two_tetraSqSum]
  norm_num [octahedron_tetra_sq_sum]

/-- The standard octahedron with its vertices labelled in antipodal pairs. -/
def octahedron : Fin 6 → Vec3 := ![e₁, ne₁, e₂, ne₂, e₃, ne₃]

lemma octahedron_unit (i : Fin 6) : (octahedron i).normSq = 1 := by
  fin_cases i <;> norm_num [octahedron, Vec3.normSq, e₁, e₂, e₃, ne₁, ne₂, ne₃]

lemma octahedron_isOctahedron : IsOctahedron octahedron := by
  refine ⟨e₁, e₂, e₃, Equiv.refl _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact octahedron_unit 0
  · exact octahedron_unit 2
  · exact octahedron_unit 4
  · simp [Vec3.dot, e₁, e₂]
  · simp [Vec3.dot, e₁, e₃]
  · simp [Vec3.dot, e₂, e₃]
  · intro i
    fin_cases i <;> rfl

lemma octahedron_sixScore : sixScore octahedron = 6 / (2 + Real.sqrt 3) ^ 3 := by
  norm_num [sixScore, fourLabels_eq, Finset.sum_insert, Finset.sum_singleton,
    octahedron, tetScore, tetDet, tetDoubleArea, faceDoubleArea, Vec3.cross, Vec3.normSq,
    det3, e₁, e₂, e₃, ne₁, ne₂, ne₃]
  have h : 0 < 2 + Real.sqrt 3 := by positivity
  field_simp
  ring

theorem octahedron_meanSphericity :
    meanSphericity octahedron = 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) := by
  rw [meanSphericity, octahedron_sixScore]
  have h : 0 < 2 + Real.sqrt 3 := by positivity
  field_simp
  ring

end Protect4
