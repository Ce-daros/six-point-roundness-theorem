import Protect4.AntipodalScore
import Protect4.CenterBound

/-! Sharp inequality for six vertices in three antipodal pairs. -/

namespace Protect4

private lemma antipodalPairScore_bound {a b c : Vec3}
    (ha : a.normSq = 1) (hb : b.normSq = 1) (hc : c.normSq = 1) :
    antipodalPairScore a b c ≤ 1 / (2 + Real.sqrt 3) ^ 3 ∧
      (antipodalPairScore a b c = 1 / (2 + Real.sqrt 3) ^ 3 →
        gramDelta (a.dot b) (a.dot c) (b.dot c) = 1) := by
  let d := gramDelta (a.dot b) (a.dot c) (b.dot c)
  let r := b.dot c
  let K := 2 + Real.sqrt 3
  have hdalt : gramDelta (a.dot b) (a.dot (-c)) (b.dot (-c)) = d := by
    simp only [d, dot_neg_right, gramDelta]
    ring
  have hd : 0 ≤ d := by
    rw [show d = gramDelta (a.dot b) (a.dot c) (b.dot c) from rfl,
      ← det3_sq_eq_gramDelta ha hb hc]
    positivity
  by_cases hz : d = 0
  · have h₁ : tetDet a (-a) b c = 0 := by
      have h := tetDet_antipodal_sq a b c
      rw [det3_sq_eq_gramDelta ha hb hc] at h
      change tetDet a (-a) b c ^ 2 = 4 * d at h
      rw [hz] at h
      nlinarith
    have h₂ : tetDet a (-a) b (-c) = 0 := by
      have h := tetDet_antipodal_sq a b (-c)
      rw [det3_sq_eq_gramDelta ha hb (by rwa [normSq_neg]), hdalt, hz] at h
      nlinarith
    have hzscore : antipodalPairScore a b c = 0 := by
      simp [antipodalPairScore, tetScore_eq_zero_of_tetDet_eq_zero h₁,
        tetScore_eq_zero_of_tetDet_eq_zero h₂]
    have hk : 0 < 1 / K ^ 3 := by dsimp [K]; positivity
    change antipodalPairScore a b c ≤ 1 / K ^ 3 ∧
      (antipodalPairScore a b c = 1 / K ^ 3 → d = 1)
    exact ⟨hzscore ▸ hk.le, fun heq => by linarith only [heq, hzscore, hk]⟩
  have hdpos := lt_of_le_of_ne hd (Ne.symm hz)
  have hr2 : r ^ 2 ≤ 1 := dot_sq_le_one hb hc
  have hdet : d ≤ 1 - r ^ 2 := gram_delta_le_c rfl hr2
  have hrl : -1 < r := by nlinarith only [hdpos, hdet, sq_nonneg (r + 1)]
  have hru : r < 1 := by nlinarith only [hdpos, hdet, sq_nonneg (r - 1)]
  let U := Real.sqrt (1 - r ^ 2 + 2 * d / (1 + r))
  let V := Real.sqrt (1 - r ^ 2 + 2 * d / (1 - r))
  have hUsq : U ^ 2 = 1 - r ^ 2 + 2 * d / (1 + r) := by
    apply Real.sq_sqrt
    have h : 0 < 1 + r := by linarith
    have h' : 0 ≤ 1 - r ^ 2 := by linarith
    positivity
  have hVsq : V ^ 2 = 1 - r ^ 2 + 2 * d / (1 - r) := by
    apply Real.sq_sqrt
    have h : 0 < 1 - r := by linarith
    have h' : 0 ≤ 1 - r ^ 2 := by linarith
    positivity
  have h := center_reciprocal_bound hdpos hdet (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hUsq hVsq
  dsimp only at h
  let score := d * (1 / (2 * Real.sqrt (Real.sqrt d) + U) ^ 3 +
    1 / (2 * Real.sqrt (Real.sqrt d) + V) ^ 3)
  change score ≤ 2 / K ^ 3 ∧ (score = 2 / K ^ 3 → d = 1 ∧ r = 0) at h
  have h₁ := tetScore_antipodal_lowerArea_bound ha hb hc hrl hru
  have h₂ := tetScore_antipodal_lowerArea_bound (u := a) (v := b) (w := -c) ha hb
    (by rwa [normSq_neg]) (by rw [dot_neg_right]; change -1 < -r; linarith)
    (by rw [dot_neg_right]; change -r < 1; linarith)
  rw [hdalt, dot_neg_right] at h₂
  change tetScore a (-a) b c ≤ d / (2 * (2 * Real.sqrt (Real.sqrt d) + U) ^ 3) at h₁
  change tetScore a (-a) b (-c) ≤ d / (2 * (2 * Real.sqrt (Real.sqrt d) +
    Real.sqrt (1 - (-r) ^ 2 + 2 * d / (1 + -r))) ^ 3) at h₂
  rw [neg_sq, ← sub_eq_add_neg] at h₂
  change tetScore a (-a) b (-c) ≤ d / (2 * (2 * Real.sqrt (Real.sqrt d) + V) ^ 3) at h₂
  have hscore : antipodalPairScore a b c ≤ score / 2 := by
    have hsum := add_le_add h₁ h₂
    unfold antipodalPairScore score
    rw [mul_add, ← mul_div_assoc, ← mul_div_assoc, mul_one, add_div]
    simpa only [mul_comm (2 : ℝ), div_mul_eq_div_div] using hsum
  change antipodalPairScore a b c ≤ 1 / K ^ 3 ∧
    (antipodalPairScore a b c = 1 / K ^ 3 → d = 1)
  have hK : (2 : ℝ) / K ^ 3 = 2 * (1 / K ^ 3) := by ring
  rw [hK] at h
  refine ⟨by linarith only [hscore, h.1], ?_⟩
  intro heq
  have hscore_eq : score = 2 * (1 / K ^ 3) := by linarith only [hscore, h.1, heq]
  exact (h.2 hscore_eq).1

private lemma dot_zero_of_gramDelta_eq_one {a b c : Vec3}
    (hb : b.normSq = 1) (hc : c.normSq = 1)
    (h : gramDelta (a.dot b) (a.dot c) (b.dot c) = 1) :
    a.dot b = 0 ∧ a.dot c = 0 ∧ b.dot c = 0 := by
  have hr := dot_sq_le_one hb hc
  have hdet := gram_delta_le_c (p := a.dot b) (q := a.dot c) (r := b.dot c) rfl hr
  change gramDelta (a.dot b) (a.dot c) (b.dot c) ≤ _ at hdet
  have hr0 : b.dot c = 0 := by nlinarith only [hdet, h, sq_nonneg (b.dot c)]
  simp only [hr0, gramDelta, mul_zero, add_zero] at h
  exact ⟨by nlinarith only [h, sq_nonneg (a.dot c)], by nlinarith only [h, sq_nonneg (a.dot b)], hr0⟩

theorem antipodal_sixScore_le {a b c : Vec3}
    (ha : a.normSq = 1) (hb : b.normSq = 1) (hc : c.normSq = 1) :
    sixScore (antipodalConfiguration a b c) ≤ 6 / (2 + Real.sqrt 3) ^ 3 ∧
      (sixScore (antipodalConfiguration a b c) = 6 / (2 + Real.sqrt 3) ^ 3 →
        a.dot b = 0 ∧ a.dot c = 0 ∧ b.dot c = 0) := by
  have h₁ := antipodalPairScore_bound ha hb hc
  have h₂ := antipodalPairScore_bound hb ha hc
  have h₃ := antipodalPairScore_bound hc ha hb
  have hK : (6 : ℝ) / (2 + Real.sqrt 3) ^ 3 = 6 * (1 / (2 + Real.sqrt 3) ^ 3) := by ring
  rw [sixScore_antipodal, hK]
  constructor
  · linarith only [h₁.1, h₂.1, h₃.1]
  · intro h
    have hscore : antipodalPairScore a b c = 1 / (2 + Real.sqrt 3) ^ 3 := by
      linarith only [h, h₁.1, h₂.1, h₃.1]
    exact dot_zero_of_gramDelta_eq_one hb hc (h₁.2 hscore)


private lemma tetScore_orthogonal_axes {a b c : Vec3}
    (ha : a.normSq = 1) (hb : b.normSq = 1) (hc : c.normSq = 1)
    (hab : a.dot b = 0) (hac : a.dot c = 0) (hbc : b.dot c = 0) :
    tetScore a (-a) b c = 1 / (2 * (2 + Real.sqrt 3) ^ 3) := by
  have hface₁ : faceDoubleArea a b c = Real.sqrt 3 := by
    rw [faceDoubleArea, face_vw_square_eq ha hb hc, hab, hac, hbc]
    norm_num
  have hface₂ : faceDoubleArea (-a) b c = Real.sqrt 3 := by
    rw [faceDoubleArea, face_vw_square_eq (by rwa [normSq_neg]) hb hc,
      dot_neg_left, dot_neg_left, hab, hac, hbc]
    norm_num
  rw [tetScore, tetDet_antipodal_sq, det3_sq_eq_gramDelta ha hb hc, tetDoubleArea,
    face_antipodal_eq ha hb, face_antipodal_eq ha hc, hface₁, hface₂, gramDelta, hab, hac, hbc]
  norm_num
  have hk : 0 < 2 + Real.sqrt 3 := by positivity
  field_simp
  ring

private lemma antipodalPairScore_orthogonal_axes {a b c : Vec3}
    (ha : a.normSq = 1) (hb : b.normSq = 1) (hc : c.normSq = 1)
    (hab : a.dot b = 0) (hac : a.dot c = 0) (hbc : b.dot c = 0) :
    antipodalPairScore a b c = 1 / (2 + Real.sqrt 3) ^ 3 := by
  rw [antipodalPairScore, tetScore_orthogonal_axes ha hb hc hab hac hbc,
    tetScore_orthogonal_axes ha hb (by rwa [normSq_neg]) hab
      (by rw [dot_neg_right, hac, neg_zero]) (by rw [dot_neg_right, hbc, neg_zero])]
  rw [mul_comm (2 : ℝ), div_mul_eq_div_div]
  ring

theorem antipodal_meanSphericity_le {a b c : Vec3}
    (ha : a.normSq = 1) (hb : b.normSq = 1) (hc : c.normSq = 1) :
    meanSphericity (antipodalConfiguration a b c) ≤ 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) ∧
      (meanSphericity (antipodalConfiguration a b c) = 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) ↔
        a.dot b = 0 ∧ a.dot c = 0 ∧ b.dot c = 0) := by
  have hcst : 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) =
      (8 * Real.pi / 15) * (6 / (2 + Real.sqrt 3) ^ 3) := by
    have hk : 0 < 2 + Real.sqrt 3 := by positivity
    field_simp
    ring
  have hp : 0 < 8 * Real.pi / 15 := by positivity
  rw [meanSphericity, hcst, mul_le_mul_iff_right₀ hp]
  have h := antipodal_sixScore_le ha hb hc
  refine ⟨h.1, ?_⟩
  rw [mul_right_inj' hp.ne']
  refine ⟨h.2, ?_⟩
  rintro ⟨hab, hac, hbc⟩
  rw [sixScore_antipodal,
    antipodalPairScore_orthogonal_axes ha hb hc hab hac hbc,
    antipodalPairScore_orthogonal_axes hb ha hc (by rwa [dot_comm b a]) hbc hac,
    antipodalPairScore_orthogonal_axes hc ha hb (by rwa [dot_comm c a]) (by rwa [dot_comm c b]) hab]
  ring

end Protect4
