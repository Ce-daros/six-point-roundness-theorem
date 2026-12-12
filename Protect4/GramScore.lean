import Protect4.CenterGeometry

/-! The score in terms of the six squared edge lengths of a tetrahedron. -/

namespace Protect4

/-- Squared distance obtained from the coordinate model. -/
def sqDist (a b : Vec3) : ℝ := (b - a).normSq

private lemma law_cosines (a b c : Vec3) :
    (b - a).dot (c - a) = (sqDist a b + sqDist a c - sqDist b c) / 2 := by
  simp only [Vec3.dot, Vec3.normSq, sqDist, sub_x, sub_y, sub_z]
  ring

/-- The squared double area of a triangle computed from its squared edge lengths. -/
noncomputable def faceAreaSqOfEdges (ab ac bc : ℝ) : ℝ := ab * ac - ((ab + ac - bc) / 2) ^ 2

lemma faceDoubleArea_eq_sqrt_edge_formula (a b c : Vec3) :
    faceDoubleArea a b c =
      Real.sqrt (faceAreaSqOfEdges (sqDist a b) (sqDist a c) (sqDist b c)) := by
  simp only [faceDoubleArea, faceAreaSqOfEdges, cross_normSq, law_cosines, sqDist]

/-- Gram determinant of the three edges at the first vertex, using squared lengths. -/
noncomputable def tetDetSqOfEdges (ab ac ad bc bd cd : ℝ) : ℝ :=
  let x := (ab + ac - bc) / 2
  let y := (ab + ad - bd) / 2
  let z := (ac + ad - cd) / 2
  ab * ac * ad - ab * z ^ 2 - ac * y ^ 2 - ad * x ^ 2 + 2 * x * y * z

lemma tetDet_sq_eq_edge_formula (a b c d : Vec3) :
    tetDet a b c d ^ 2 =
      tetDetSqOfEdges (sqDist a b) (sqDist a c) (sqDist a d)
        (sqDist b c) (sqDist b d) (sqDist c d) := by
  have hgram (p q r : Vec3) :
      det3 p q r ^ 2 = p.normSq * q.normSq * r.normSq -
        p.normSq * (q.dot r) ^ 2 - q.normSq * (p.dot r) ^ 2 -
        r.normSq * (p.dot q) ^ 2 + 2 * p.dot q * p.dot r * q.dot r := by
    simp only [det3, Vec3.normSq, Vec3.dot]
    ring
  simp only [tetDet, hgram, law_cosines, tetDetSqOfEdges, sqDist]

/-- Tetrahedral score written solely as a function of the squared edge lengths. -/
noncomputable def tetScoreOfEdges (ab ac ad bc bd cd : ℝ) : ℝ :=
  tetDetSqOfEdges ab ac ad bc bd cd /
    (Real.sqrt (faceAreaSqOfEdges ab ac bc) + Real.sqrt (faceAreaSqOfEdges ab ad bd) +
      Real.sqrt (faceAreaSqOfEdges ac ad cd) + Real.sqrt (faceAreaSqOfEdges bc bd cd)) ^ 3

theorem tetScore_eq_edge_formula (a b c d : Vec3) :
    tetScore a b c d =
      tetScoreOfEdges (sqDist a b) (sqDist a c) (sqDist a d)
        (sqDist b c) (sqDist b d) (sqDist c d) := by
  simp only [tetScore, tetDoubleArea, tetScoreOfEdges, tetDet_sq_eq_edge_formula,
    faceDoubleArea_eq_sqrt_edge_formula]

lemma sqDist_eq_two_sub_twice_dot {a b : Vec3} (ha : a.normSq = 1) (hb : b.normSq = 1) :
    sqDist a b = 2 - 2 * a.dot b := by
  simp only [sqDist, Vec3.normSq, Vec3.dot, sub_x, sub_y, sub_z] at ha hb ⊢
  nlinarith only [ha, hb]

/-- A six-point score viewed as a function of a real Gram matrix. -/
noncomputable def sixScoreOfGram (G : Matrix (Fin 6) (Fin 6) ℝ) : ℝ :=
  let edge (i j : Fin 6) := 2 - 2 * G i j
  ∑ t ∈ fourLabels, tetScoreOfEdges
    (edge t.1 t.2.1) (edge t.1 t.2.2.1) (edge t.1 t.2.2.2)
    (edge t.2.1 t.2.2.1) (edge t.2.1 t.2.2.2) (edge t.2.2.1 t.2.2.2)

theorem sixScore_eq_gram_formula (x : Fin 6 → Vec3) (h : ∀ i, (x i).normSq = 1) :
    sixScore x = sixScoreOfGram (fun i j => (x i).dot (x j)) := by
  unfold sixScore sixScoreOfGram
  apply Finset.sum_congr rfl
  intro t _
  simp only [tetScore_eq_edge_formula, sqDist_eq_two_sub_twice_dot (h _) (h _)]


/-- The Gram matrix of the six labelled vectors. -/
def configurationGram (x : Fin 6 → Vec3) : Matrix (Fin 6) (Fin 6) ℝ :=
  fun i j => (x i).dot (x j)

private def configurationRows (x : Fin 6 → Vec3) : Matrix (Fin 6) (Fin 3) ℝ :=
  fun i => ![(x i).x, (x i).y, (x i).z]

theorem configurationGram_factor (x : Fin 6 → Vec3) :
    configurationGram x = configurationRows x * (configurationRows x).transpose := by
  ext i j
  simp [configurationGram, configurationRows, Matrix.mul_apply, Fin.sum_univ_succ, Vec3.dot,
    add_assoc]

theorem configurationGram_posSemidef (x : Fin 6 → Vec3) :
    (configurationGram x).PosSemidef := by
  rw [configurationGram_factor, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem configurationGram_rank_le (x : Fin 6 → Vec3) :
    (configurationGram x).rank ≤ 3 := by
  rw [configurationGram_factor]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

theorem configurationGram_diagonal (x : Fin 6 → Vec3) (hu : ∀ i, (x i).normSq = 1)
    (i : Fin 6) : configurationGram x i i = 1 := by
  simpa [configurationGram, Vec3.dot, Vec3.normSq, pow_two] using hu i

theorem configurationGram_fourMinor_zero (x : Fin 6 → Vec3) (i j : Fin 4 → Fin 6) :
    ((configurationGram x).submatrix i j).det = 0 := by
  by_contra h
  have hr := Matrix.rank_of_det_ne_zero h
  have hs := (Matrix.rank_submatrix_le (configurationGram x) i j).trans
    (configurationGram_rank_le x)
  rw [hr] at hs
  norm_num at hs


/-- For unit vertices the triangular area splits into the product of the
three squared chord lengths and a squared determinant at the sphere center. -/
theorem unitTriangle_doubleArea_sq {a b c : Vec3}
    (ha : a.normSq = 1) (hb : b.normSq = 1) (hc : c.normSq = 1) :
    4 * ((b - a).cross (c - a)).normSq =
      sqDist a b * sqDist a c * sqDist b c + 4 * det3 a b c ^ 2 := by
  rw [cross_normSq, law_cosines, det3_sq_eq_gramDelta ha hb hc]
  change 4 * (sqDist a b * sqDist a c - ((sqDist a b + sqDist a c - sqDist b c) / 2) ^ 2) = _
  rw [sqDist_eq_two_sub_twice_dot ha hb, sqDist_eq_two_sub_twice_dot ha hc,
    sqDist_eq_two_sub_twice_dot hb hc]
  unfold gramDelta
  ring

lemma sqDist_pos_of_ne {a b : Vec3} (hne : a ≠ b) : 0 < sqDist a b := by
  have hn : 0 ≤ sqDist a b := by unfold sqDist Vec3.normSq; positivity
  apply lt_of_le_of_ne hn
  intro hz
  have h : (b.x - a.x) ^ 2 + (b.y - a.y) ^ 2 + (b.z - a.z) ^ 2 = 0 := by
    simpa only [sqDist, Vec3.normSq, sub_x, sub_y, sub_z] using hz.symm
  have hx : a.x = b.x := by
    nlinarith only [h, sq_nonneg (b.y - a.y), sq_nonneg (b.z - a.z)]
  have hy : a.y = b.y := by
    nlinarith only [h, sq_nonneg (b.x - a.x), sq_nonneg (b.z - a.z)]
  have hz : a.z = b.z := by
    nlinarith only [h, sq_nonneg (b.x - a.x), sq_nonneg (b.y - a.y)]
  apply hne
  cases a
  cases b
  congr

theorem unitTriangle_faceDoubleArea_pos {a b c : Vec3}
    (ha : a.normSq = 1) (hb : b.normSq = 1) (hc : c.normSq = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    0 < faceDoubleArea a b c := by
  apply Real.sqrt_pos.2
  have h := unitTriangle_doubleArea_sq ha hb hc
  have hprod := mul_pos (mul_pos (sqDist_pos_of_ne hab) (sqDist_pos_of_ne hac))
    (sqDist_pos_of_ne hbc)
  linarith only [h, hprod, sq_nonneg (det3 a b c)]

end Protect4
