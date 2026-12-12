import Protect4.Sphericity
import Protect4.CenterReduction

/-! Surface and volume formulas for a tetrahedron containing an antipodal pair. -/

namespace Protect4

lemma cross_normSq (a b : Vec3) :
    (a.cross b).normSq = a.normSq * b.normSq - a.dot b ^ 2 := by
  simp only [Vec3.cross, Vec3.normSq, Vec3.dot]
  ring

lemma sqrt_pair_lower (b l h : ℝ) (hh : 0 ≤ h) :
    Real.sqrt (b ^ 2 + h) ≤
      (Real.sqrt ((b - l) ^ 2 + h) + Real.sqrt ((b + l) ^ 2 + h)) / 2 := by
  let x := Real.sqrt ((b - l) ^ 2 + h)
  let y := Real.sqrt ((b + l) ^ 2 + h)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = (b - l) ^ 2 + h := Real.sq_sqrt (by positivity)
  have hy2 : y ^ 2 = (b + l) ^ 2 + h := Real.sq_sqrt (by positivity)
  have hprod : (x * y) ^ 2 = (b ^ 2 + h - l ^ 2) ^ 2 + 4 * h * l ^ 2 := by
    rw [mul_pow, hx2, hy2]
    ring
  have hxy : b ^ 2 + h - l ^ 2 ≤ x * y := by
    by_cases hbl : 0 ≤ b ^ 2 + h - l ^ 2
    · apply le_of_not_gt
      intro hlt
      have hlt2 := pow_lt_pow_left₀ hlt (mul_nonneg hx hy) (by decide : 2 ≠ 0)
      have hterm : 0 ≤ 4 * h * l ^ 2 := by positivity
      linarith
    · exact (le_of_not_ge hbl).trans (mul_nonneg hx hy)
  have hs : (Real.sqrt (b ^ 2 + h)) ^ 2 = b ^ 2 + h := Real.sq_sqrt (by positivity)
  change Real.sqrt (b ^ 2 + h) ≤ (x + y) / 2
  apply le_of_not_gt
  intro hlt
  have hlt2 := pow_lt_pow_left₀ hlt (show 0 ≤ (x + y) / 2 by positivity) (by decide : 2 ≠ 0)
  nlinarith only [hlt2, hs, hx2, hy2, hxy]

/-- The determinant of the Gram matrix of three unit axes. -/
def gramDelta (p q r : ℝ) : ℝ := 1 + 2 * p * q * r - p ^ 2 - q ^ 2 - r ^ 2

lemma det3_sq_eq_gramDelta {u v w : Vec3}
    (hu : u.normSq = 1) (hv : v.normSq = 1) (hw : w.normSq = 1) :
    det3 u v w ^ 2 = gramDelta (u.dot v) (u.dot w) (v.dot w) := by
  have h :
      det3 u v w ^ 2 =
        u.normSq * v.normSq * w.normSq + 2 * u.dot v * u.dot w * v.dot w -
          u.normSq * (v.dot w) ^ 2 - v.normSq * (u.dot w) ^ 2 - w.normSq * (u.dot v) ^ 2 := by
    simp only [det3, Vec3.normSq, Vec3.dot]
    ring
  rw [h, hu, hv, hw]
  unfold gramDelta
  ring

@[simp] lemma neg_x (u : Vec3) : (-u).x = -u.x := rfl
@[simp] lemma neg_y (u : Vec3) : (-u).y = -u.y := rfl
@[simp] lemma neg_z (u : Vec3) : (-u).z = -u.z := rfl

lemma tetDet_antipodal_sq (u v w : Vec3) :
    tetDet u (-u) v w ^ 2 = 4 * det3 u v w ^ 2 := by
  simp only [tetDet, det3, sub_x, sub_y, sub_z, neg_x, neg_y, neg_z]
  ring

lemma face_antipodal_eq {u v : Vec3} (hu : u.normSq = 1) (hv : v.normSq = 1) :
    faceDoubleArea u (-u) v = 2 * Real.sqrt (1 - (u.dot v) ^ 2) := by
  have hpoly : ((-u - u).cross (v - u)).normSq =
      4 * (u.normSq * v.normSq - (u.dot v) ^ 2) := by
    simp only [Vec3.cross, Vec3.normSq, Vec3.dot, sub_x, sub_y, sub_z, neg_x, neg_y, neg_z]
    ring
  rw [faceDoubleArea, hpoly, hu, hv, one_mul, Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ))]
  norm_num

lemma face_vw_square_eq {u v w : Vec3}
    (hu : u.normSq = 1) (hv : v.normSq = 1) (hw : w.normSq = 1) :
    (((v - u).cross (w - u)).normSq) =
      (1 - v.dot w) * (3 + v.dot w) - (u.dot v - u.dot w) ^ 2 -
        2 * (1 - v.dot w) * (u.dot v + u.dot w) := by
  have h :
      (((v - u).cross (w - u)).normSq) =
        ((v - u).normSq * (w - u).normSq - ((v - u).dot (w - u)) ^ 2) := cross_normSq _ _
  have hnorm (a b : Vec3) : (a - b).normSq = a.normSq + b.normSq - 2 * b.dot a := by
    simp only [Vec3.normSq, Vec3.dot, sub_x, sub_y, sub_z]
    ring
  have hdot :
      (v - u).dot (w - u) = v.dot w - u.dot w - u.dot v + u.normSq := by
    simp only [Vec3.normSq, Vec3.dot, sub_x, sub_y, sub_z]
    ring
  rw [h, hnorm, hnorm, hdot, hu, hv, hw]
  ring

lemma normSq_neg (u : Vec3) : (-u).normSq = u.normSq := by
  simp [Vec3.normSq, neg_x, neg_y, neg_z]

lemma dot_neg_left (u v : Vec3) : (-u).dot v = -u.dot v := by
  simp only [Vec3.dot, neg_x, neg_y, neg_z]
  ring

/-- Lower bound for the two face double areas sharing the edge `vw`. -/
lemma shared_face_area_lower {u v w : Vec3}
    (hu : u.normSq = 1) (hv : v.normSq = 1) (hw : w.normSq = 1)
    (hr₁ : -1 < v.dot w) (hr₂ : v.dot w < 1) :
    2 * Real.sqrt (1 - (v.dot w) ^ 2 +
        2 * gramDelta (u.dot v) (u.dot w) (v.dot w) / (1 + v.dot w)) ≤
      faceDoubleArea u v w + faceDoubleArea (-u) v w := by
  let p := u.dot v
  let q := u.dot w
  let r := v.dot w
  let d := gramDelta p q r
  let b := Real.sqrt (1 - r ^ 2)
  let l := (1 - r) * (p + q) / b
  let h := 2 * d / (1 + r)
  have hrp : 0 < 1 + r := by dsimp [r]; linarith
  have hrm : 0 < 1 - r := by dsimp [r]; linarith
  have hc : 0 < 1 - r ^ 2 := by
    nlinarith only [mul_pos hrp hrm]
  have hb : 0 < b := Real.sqrt_pos.2 hc
  have hb2 : b ^ 2 = 1 - r ^ 2 := Real.sq_sqrt hc.le
  have hd : 0 ≤ d := by
    change 0 ≤ gramDelta (u.dot v) (u.dot w) (v.dot w)
    rw [← det3_sq_eq_gramDelta hu hv hw]
    positivity
  have hh : 0 ≤ h := div_nonneg (by positivity) hrp.le
  have hbl : b * l = (1 - r) * (p + q) := by
    dsimp [l]
    field_simp [hb.ne']
  have hlsq : l ^ 2 = (1 - r) * (p + q) ^ 2 / (1 + r) := by
    apply (eq_div_iff hrp.ne').2
    have hsq : (b * l) ^ 2 = ((1 - r) * (p + q)) ^ 2 := congrArg (fun t : ℝ => t ^ 2) hbl
    rw [mul_pow, hb2] at hsq
    have hzero : (1 - r) * (l ^ 2 * (1 + r) - (1 - r) * (p + q) ^ 2) = 0 := by
      nlinarith only [hsq]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hrm.ne')
  have hsum : b ^ 2 + l ^ 2 + h = (1 - r) * (3 + r) - (p - q) ^ 2 := by
    rw [hb2, hlsq]
    dsimp [h, d, gramDelta]
    field_simp [hrp.ne']
    ring
  have h₁ : faceDoubleArea u v w = Real.sqrt ((b - l) ^ 2 + h) := by
    rw [faceDoubleArea, face_vw_square_eq hu hv hw]
    congr 1
    change (1 - r) * (3 + r) - (p - q) ^ 2 - 2 * (1 - r) * (p + q) = _
    nlinarith only [hsum, hbl]
  have h₂ : faceDoubleArea (-u) v w = Real.sqrt ((b + l) ^ 2 + h) := by
    rw [faceDoubleArea, face_vw_square_eq (by rwa [normSq_neg]) hv hw, dot_neg_left, dot_neg_left]
    congr 1
    change (1 - r) * (3 + r) - (-p - -q) ^ 2 - 2 * (1 - r) * (-p + -q) = _
    nlinarith only [hsum, hbl]
  change 2 * Real.sqrt (1 - r ^ 2 + h) ≤ _
  rw [h₁, h₂, ← hb2]
  linarith only [sqrt_pair_lower b l h hh]


lemma dot_comm (u v : Vec3) : u.dot v = v.dot u := by
  simp only [Vec3.dot]
  ring

lemma dot_neg_right (u v : Vec3) : u.dot (-v) = -u.dot v := by
  rw [dot_comm u (-v), dot_neg_left, dot_comm v u]

lemma dot_sq_le_one {u v : Vec3} (hu : u.normSq = 1) (hv : v.normSq = 1) :
    u.dot v ^ 2 ≤ 1 := by
  have h : 0 ≤ (u.cross v).normSq := by unfold Vec3.normSq; positivity
  rw [cross_normSq, hu, hv, one_mul] at h
  linarith

/-- Half of the lower bound on the total face double area. -/
noncomputable def centerDenominator (d r : ℝ) : ℝ :=
  2 * Real.sqrt (Real.sqrt d) + Real.sqrt (1 - r ^ 2 + 2 * d / (1 + r))

lemma tetDoubleArea_antipodal_lower {u v w : Vec3}
    (hu : u.normSq = 1) (hv : v.normSq = 1) (hw : w.normSq = 1)
    (hr₁ : -1 < v.dot w) (hr₂ : v.dot w < 1) :
    2 * centerDenominator (gramDelta (u.dot v) (u.dot w) (v.dot w)) (v.dot w) ≤
      tetDoubleArea u (-u) v w := by
  let d := gramDelta (u.dot v) (u.dot w) (v.dot w)
  let a := Real.sqrt (1 - (u.dot v) ^ 2)
  let b := Real.sqrt (1 - (u.dot w) ^ 2)
  have hd : 0 ≤ d := by
    change 0 ≤ gramDelta (u.dot v) (u.dot w) (v.dot w)
    rw [← det3_sq_eq_gramDelta hu hv hw]
    positivity
  have hprod : d ≤ (a * b) ^ 2 := by
    have ha : a ^ 2 = 1 - (u.dot v) ^ 2 :=
      Real.sq_sqrt (sub_nonneg.mpr (dot_sq_le_one hu hv))
    have hb : b ^ 2 = 1 - (u.dot w) ^ 2 :=
      Real.sq_sqrt (sub_nonneg.mpr (dot_sq_le_one hu hw))
    rw [mul_pow, ha, hb]
    dsimp [d, gramDelta]
    nlinarith only [sq_nonneg (v.dot w - u.dot v * u.dot w)]
  have hcommon := fourth_root_le_half_add (Real.sqrt_nonneg (1 - (u.dot v) ^ 2))
    (Real.sqrt_nonneg (1 - (u.dot w) ^ 2)) hd hprod
  have hshared := shared_face_area_lower hu hv hw hr₁ hr₂
  rw [tetDoubleArea, face_antipodal_eq hu hv, face_antipodal_eq hu hw]
  unfold centerDenominator
  change 2 * (2 * Real.sqrt (Real.sqrt d) + _) ≤ 2 * a + 2 * b + _ + _
  linarith only [hcommon, hshared]

lemma tetScore_antipodal_lowerArea_bound {u v w : Vec3}
    (hu : u.normSq = 1) (hv : v.normSq = 1) (hw : w.normSq = 1)
    (hr₁ : -1 < v.dot w) (hr₂ : v.dot w < 1) :
    tetScore u (-u) v w ≤
      gramDelta (u.dot v) (u.dot w) (v.dot w) /
        (2 * (centerDenominator (gramDelta (u.dot v) (u.dot w) (v.dot w)) (v.dot w)) ^ 3) := by
  let d := gramDelta (u.dot v) (u.dot w) (v.dot w)
  let k := centerDenominator d (v.dot w)
  have hd : 0 ≤ d := by
    change 0 ≤ gramDelta (u.dot v) (u.dot w) (v.dot w)
    rw [← det3_sq_eq_gramDelta hu hv hw]
    positivity
  rw [tetScore, tetDet_antipodal_sq, det3_sq_eq_gramDelta hu hv hw]
  change 4 * d / tetDoubleArea u (-u) v w ^ 3 ≤ d / (2 * k ^ 3)
  by_cases hz : d = 0
  · simp [hz]
  have hdpos := lt_of_le_of_ne hd (Ne.symm hz)
  have hk : 0 < k := by unfold k centerDenominator; positivity
  have ha : 2 * k ≤ tetDoubleArea u (-u) v w := tetDoubleArea_antipodal_lower hu hv hw hr₁ hr₂
  calc
    _ ≤ 4 * d / (2 * k) ^ 3 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_left₀ (by positivity) ha 3
    _ = _ := by field_simp; ring

end Protect4
