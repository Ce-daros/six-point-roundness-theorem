import Protect4.CenterGeometry

/-! Decomposition of the six-point score for three antipodal pairs. -/

namespace Protect4

private lemma face_swap₁ (a b c : Vec3) :
    faceDoubleArea b a c = faceDoubleArea a b c := by
  unfold faceDoubleArea
  congr 1
  simp only [Vec3.cross, Vec3.normSq, sub_x, sub_y, sub_z]
  ring

private lemma face_swap₂ (a b c : Vec3) :
    faceDoubleArea a c b = faceDoubleArea a b c := by
  unfold faceDoubleArea
  congr 1
  simp only [Vec3.cross, Vec3.normSq, sub_x, sub_y, sub_z]
  ring

private lemma face_neg (a b c : Vec3) :
    faceDoubleArea (-a) (-b) (-c) = faceDoubleArea a b c := by
  unfold faceDoubleArea
  congr 1
  simp only [Vec3.cross, Vec3.normSq, sub_x, sub_y, sub_z, neg_x, neg_y, neg_z]
  ring

lemma tetScore_swap₁ (a b c d : Vec3) : tetScore b a c d = tetScore a b c d := by
  have hdet : tetDet b a c d ^ 2 = tetDet a b c d ^ 2 := by
    simp only [tetDet, det3, sub_x, sub_y, sub_z]
    ring
  rw [tetScore, tetScore, hdet]
  congr 2
  simp only [tetDoubleArea, face_swap₁ a b c, face_swap₁ a b d]
  ring

lemma tetScore_swap₂ (a b c d : Vec3) : tetScore a c b d = tetScore a b c d := by
  have hdet : tetDet a c b d ^ 2 = tetDet a b c d ^ 2 := by
    simp only [tetDet, det3, sub_x, sub_y, sub_z]
    ring
  rw [tetScore, tetScore, hdet]
  congr 2
  simp only [tetDoubleArea, face_swap₂ a b c, face_swap₁ b c d]
  ring

lemma tetScore_swap₃ (a b c d : Vec3) : tetScore a b d c = tetScore a b c d := by
  have hdet : tetDet a b d c ^ 2 = tetDet a b c d ^ 2 := by
    simp only [tetDet, det3, sub_x, sub_y, sub_z]
    ring
  rw [tetScore, tetScore, hdet]
  congr 2
  simp only [tetDoubleArea, face_swap₂ a c d, face_swap₂ b c d]
  ring

private lemma tetScore_neg (a b c d : Vec3) :
    tetScore (-a) (-b) (-c) (-d) = tetScore a b c d := by
  have hdet : tetDet (-a) (-b) (-c) (-d) ^ 2 = tetDet a b c d ^ 2 := by
    simp only [tetDet, det3, sub_x, sub_y, sub_z, neg_x, neg_y, neg_z]
    ring
  simp only [tetScore, hdet, tetDoubleArea, face_neg]

private lemma vec_neg_neg (a : Vec3) : -(-a) = a := by
  cases a with
  | mk x y z =>
    change Vec3.mk (- -x) (- -y) (- -z) = _
    simp

private lemma tetScore_two_pairs (a b : Vec3) : tetScore a (-a) b (-b) = 0 := by
  apply tetScore_eq_zero_of_tetDet_eq_zero
  simp only [tetDet, det3, sub_x, sub_y, sub_z, neg_x, neg_y, neg_z]
  ring

private lemma tetScore_flip_both (a b c : Vec3) :
    tetScore a (-a) (-b) (-c) = tetScore a (-a) b c := by
  rw [tetScore_swap₁ (-a) a (-b) (-c)]
  simpa only [vec_neg_neg] using tetScore_neg a (-a) b c

private lemma tetScore_flip_one (a b c : Vec3) :
    tetScore a (-a) (-b) c = tetScore a (-a) b (-c) := by
  simpa only [vec_neg_neg] using tetScore_flip_both a b (-c)

private lemma tetScore_pair_middle (a b c : Vec3) :
    tetScore b a (-a) c = tetScore a (-a) b c := by
  rw [tetScore_swap₁ a b (-a) c, tetScore_swap₂ a (-a) b c]

private lemma tetScore_pair_end (a b c : Vec3) :
    tetScore b c a (-a) = tetScore a (-a) b c := by
  rw [tetScore_swap₂ b a c (-a), tetScore_swap₃ b a (-a) c, tetScore_pair_middle]

/-- The two sign choices left after identifying tetrahedra related by central inversion. -/
noncomputable def antipodalPairScore (a b c : Vec3) : ℝ :=
  tetScore a (-a) b c + tetScore a (-a) b (-c)

def antipodalConfiguration (a b c : Vec3) : Fin 6 → Vec3 :=
  ![a, -a, b, -b, c, -c]

theorem sixScore_antipodal (a b c : Vec3) :
    sixScore (antipodalConfiguration a b c) =
      2 * (antipodalPairScore a b c + antipodalPairScore b a c + antipodalPairScore c a b) := by
  classical
  norm_num [sixScore, fourLabels_eq, Finset.sum_insert, Finset.sum_singleton,
    antipodalConfiguration, antipodalPairScore]
  simp only [tetScore_two_pairs, tetScore_pair_middle b a c,
    tetScore_pair_middle b a (-c), tetScore_pair_middle b (-a) c,
    tetScore_pair_middle b (-a) (-c), tetScore_pair_end c a b,
    tetScore_pair_end c a (-b), tetScore_pair_end c (-a) b,
    tetScore_pair_end c (-a) (-b), tetScore_flip_one, vec_neg_neg]
  ring

end Protect4
