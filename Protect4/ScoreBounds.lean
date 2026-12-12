import Protect4.CenterGeometry

/-! Edge-based estimates for tetrahedral sphericity near degenerate configurations. -/

namespace Protect4

lemma normSq_nonneg (u : Vec3) : 0 ≤ u.normSq := by
  unfold Vec3.normSq
  positivity

lemma faceDoubleArea_nonneg (a b c : Vec3) : 0 ≤ faceDoubleArea a b c :=
  Real.sqrt_nonneg _

lemma tetDoubleArea_nonneg (a b c d : Vec3) : 0 ≤ tetDoubleArea a b c d := by
  unfold tetDoubleArea
  exact add_nonneg (add_nonneg (add_nonneg (faceDoubleArea_nonneg _ _ _)
    (faceDoubleArea_nonneg _ _ _)) (faceDoubleArea_nonneg _ _ _)) (faceDoubleArea_nonneg _ _ _)

lemma tetScore_nonneg (a b c d : Vec3) : 0 ≤ tetScore a b c d := by
  unfold tetScore
  exact div_nonneg (sq_nonneg _) (pow_nonneg (tetDoubleArea_nonneg _ _ _ _) _)

private lemma edge_volume_identity (p x y : Vec3) :
    p.normSq * det3 p x y ^ 2 + (p.cross x).dot (p.cross y) ^ 2 =
      (p.cross x).normSq * (p.cross y).normSq := by
  simp only [Vec3.normSq, Vec3.dot, Vec3.cross, det3]
  ring

/-- A fixed nonzero edge controls the score as the face areas tend to zero. -/
theorem tetScore_le_area_div_edgeSq {a b c d : Vec3} (h : 0 < (b - a).normSq) :
    tetScore a b c d ≤ tetDoubleArea a b c d / (16 * (b - a).normSq) := by
  let s := faceDoubleArea a b c
  let t := faceDoubleArea a b d
  let A := tetDoubleArea a b c d
  let L := (b - a).normSq
  let D := tetDet a b c d
  change 0 < L at h
  have hs : 0 ≤ s := faceDoubleArea_nonneg _ _ _
  have ht : 0 ≤ t := faceDoubleArea_nonneg _ _ _
  have hA : 0 ≤ A := tetDoubleArea_nonneg _ _ _ _
  have hs₂ : s ^ 2 = ((b - a).cross (c - a)).normSq :=
    Real.sq_sqrt (normSq_nonneg _)
  have ht₂ : t ^ 2 = ((b - a).cross (d - a)).normSq :=
    Real.sq_sqrt (normSq_nonneg _)
  have hst : L * D ^ 2 ≤ (s * t) ^ 2 := by
    have he := edge_volume_identity (b - a) (c - a) (d - a)
    change L * D ^ 2 + _ = _ at he
    rw [← hs₂, ← ht₂, ← mul_pow] at he
    linarith only [he, sq_nonneg (((b - a).cross (c - a)).dot ((b - a).cross (d - a)))]
  have hsum : s + t ≤ A := by
    unfold A tetDoubleArea
    linarith only [faceDoubleArea_nonneg a c d, faceDoubleArea_nonneg b c d]
  have hsum₂ := pow_le_pow_left₀ (add_nonneg hs ht) hsum 2
  have hprod : 4 * (s * t) ≤ A ^ 2 := by
    nlinarith only [hsum₂, sq_nonneg (s - t)]
  have hprod₂ := pow_le_pow_left₀ (show 0 ≤ 4 * (s * t) by positivity) hprod 2
  have hbound : D ^ 2 * (16 * L) ≤ A ^ 4 := by
    nlinarith only [hst, hprod₂]
  change D ^ 2 / A ^ 3 ≤ A / (16 * L)
  rcases hA.eq_or_lt with hzero | hpos
  · simp [← hzero]
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    simpa only [← pow_succ' A 3] using hbound


private lemma det_abs_le_normal_mul_area (p x n : Vec3) :
    |det3 p x n| ≤ Real.sqrt n.normSq * Real.sqrt (p.cross x).normSq := by
  have hdot : det3 p x n = (p.cross x).dot n := by
    simp only [det3, Vec3.cross, Vec3.dot]
    ring
  have hcross := normSq_nonneg ((p.cross x).cross n)
  rw [cross_normSq, ← hdot] at hcross
  have hn := Real.sq_sqrt (normSq_nonneg n)
  have hp := Real.sq_sqrt (normSq_nonneg (p.cross x))
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by decide : (2 : ℕ) ≠ 0)).1
  rw [sq_abs, mul_pow, hn, hp]
  linarith only [hcross]

private lemma det_resolve_normal (p x y n : Vec3) :
    n.normSq * det3 p x y =
      n.dot p * det3 n x y - n.dot x * det3 p y n + n.dot y * det3 p x n := by
  simp only [Vec3.normSq, Vec3.dot, det3]
  ring

private lemma det_abs_resolve_normal (p x y n : Vec3) (hp : n.dot p = 0)
    (B : ℝ) (hx : |n.dot x| ≤ B) (hy : |n.dot y| ≤ B) :
    n.normSq * |det3 p x y| ≤ B * (Real.sqrt n.normSq *
      (Real.sqrt (p.cross x).normSq + Real.sqrt (p.cross y).normSq)) := by
  have hx' := det_abs_le_normal_mul_area p x n
  have hy' := det_abs_le_normal_mul_area p y n
  have h := det_resolve_normal p x y n
  rw [hp, zero_mul, zero_sub] at h
  calc
    _ = |n.normSq * det3 p x y| := by rw [abs_mul, abs_of_nonneg (normSq_nonneg n)]
    _ ≤ |n.dot x| * |det3 p y n| + |n.dot y| * |det3 p x n| := by
      rw [h, ← abs_mul, ← abs_mul, ← neg_mul, ← abs_neg (n.dot x * det3 p y n),
        neg_mul]
      exact abs_add_le _ _
    _ ≤ B * (Real.sqrt n.normSq * Real.sqrt (p.cross y).normSq) +
          B * (Real.sqrt n.normSq * Real.sqrt (p.cross x).normSq) := by
      exact add_le_add (mul_le_mul hx hy' (abs_nonneg _) ((abs_nonneg _).trans hx))
        (mul_le_mul hy hx' (abs_nonneg _) ((abs_nonneg _).trans hy))
    _ = _ := by ring

private def chordNormal (a b : Vec3) : Vec3 := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩

private lemma chordNormal_data {a b : Vec3} (ha : a.normSq = 1) (hb : b.normSq = 1) :
    (chordNormal a b).normSq = 4 - (b - a).normSq ∧ (chordNormal a b).dot (b - a) = 0 := by
  simp only [Vec3.normSq, Vec3.dot, chordNormal, sub_x, sub_y, sub_z] at ha hb ⊢
  constructor <;> nlinarith only [ha, hb]

private lemma chordNormal_dot_le {a b c : Vec3}
    (ha : a.normSq = 1) (hc : c.normSq = 1)
    (hca : (c - a).normSq ≤ (b - a).normSq)
    (hcb : (c - b).normSq ≤ (b - a).normSq) :
    |(chordNormal a b).dot (c - a)| ≤ (b - a).normSq / 2 := by
  have hid : (chordNormal a b).dot (c - a) =
      ((b - a).normSq - (c - a).normSq - (c - b).normSq) / 2 := by
    simp only [Vec3.normSq, Vec3.dot, chordNormal, sub_x, sub_y, sub_z] at ha hc ⊢
    nlinarith only [ha, hc]
  rw [hid, abs_le]
  exact ⟨by linarith only [hca, hcb],
    by linarith only [normSq_nonneg (c - a), normSq_nonneg (c - b)]⟩

/-- A longest edge of an inscribed tetrahedron bounds its score by a function
that tends to zero with the diameter. The squared length of this edge is below four. -/
theorem tetScore_le_chord_bound {a b c d : Vec3}
    (ha : a.normSq = 1) (hb : b.normSq = 1) (hc : c.normSq = 1) (hd : d.normSq = 1)
    (hL : 0 < (b - a).normSq) (hL₄ : (b - a).normSq < 4)
    (hca : (c - a).normSq ≤ (b - a).normSq)
    (hcb : (c - b).normSq ≤ (b - a).normSq)
    (hda : (d - a).normSq ≤ (b - a).normSq)
    (hdb : (d - b).normSq ≤ (b - a).normSq) :
    tetScore a b c d ≤ Real.sqrt ((b - a).normSq) / (8 * Real.sqrt (4 - (b - a).normSq)) := by
  let L := (b - a).normSq
  let n := chordNormal a b
  let M := Real.sqrt (4 - L)
  let A := tetDoubleArea a b c d
  let D := tetDet a b c d
  let Q := tetScore a b c d
  have hL₀ : 0 < L := hL
  have hM : 0 < M := Real.sqrt_pos.2 (sub_pos.2 hL₄)
  have hM₂ : M ^ 2 = n.normSq := by
    exact (Real.sq_sqrt (sub_pos.2 hL₄).le).trans ((chordNormal_data ha hb).1.symm)
  have hproj := det_abs_resolve_normal (b - a) (c - a) (d - a) n
    (chordNormal_data ha hb).2 (L / 2) (chordNormal_dot_le ha hc hca hcb)
      (chordNormal_dot_le ha hd hda hdb)
  change n.normSq * |D| ≤ (L / 2) * (Real.sqrt n.normSq *
    (faceDoubleArea a b c + faceDoubleArea a b d)) at hproj
  rw [← hM₂, Real.sqrt_sq hM.le] at hproj
  have hsum : faceDoubleArea a b c + faceDoubleArea a b d ≤ A := by
    dsimp [A, tetDoubleArea]
    linarith only [faceDoubleArea_nonneg a c d, faceDoubleArea_nonneg b c d]
  have hp : M * |D| ≤ (L / 2) * A := by
    apply le_of_mul_le_mul_left _ hM
    calc
      _ = M ^ 2 * |D| := by ring
      _ ≤ (L / 2) * (M * (faceDoubleArea a b c + faceDoubleArea a b d)) := hproj
      _ ≤ (L / 2) * (M * A) := by gcongr
      _ = _ := by ring
  have hA : 0 ≤ A := tetDoubleArea_nonneg _ _ _ _
  have hQ : 0 ≤ Q := tetScore_nonneg _ _ _ _
  change Q ≤ Real.sqrt L / (8 * M)
  rcases hA.eq_or_lt with hzero | hpos
  · have h : Q = 0 := by change D ^ 2 / A ^ 3 = 0; simp [← hzero]
    rw [h]
    positivity
  have h₁ := tetScore_le_area_div_edgeSq (c := c) (d := d) hL
  change Q ≤ A / (16 * L) at h₁
  have h₂ : Q ≤ L ^ 2 / (4 * M ^ 2 * A) := by
    change D ^ 2 / A ^ 3 ≤ _
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hp₂ := pow_le_pow_left₀ (show 0 ≤ M * |D| by positivity) hp 2
    rw [mul_pow, sq_abs] at hp₂
    have hm := mul_le_mul_of_nonneg_right hp₂ (show 0 ≤ 4 * A by positivity)
    nlinarith only [hm]
  have hQ₂ : Q ^ 2 ≤ L / (64 * M ^ 2) := by
    calc
      _ = Q * Q := by ring
      _ ≤ (A / (16 * L)) * (L ^ 2 / (4 * M ^ 2 * A)) :=
        mul_le_mul h₁ h₂ hQ (by positivity)
      _ = _ := by field_simp; norm_num
  apply (pow_le_pow_iff_left₀ hQ (by positivity) (by decide : (2 : ℕ) ≠ 0)).1
  rw [div_pow, Real.sq_sqrt hL₀.le, mul_pow]
  norm_num
  exact hQ₂

end Protect4
