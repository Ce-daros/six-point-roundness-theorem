import Protect4.MidpointChart
import Protect4.ConjectureAssembly
import Protect4.BulkTree
import Protect4.BulkCuts

/-! Relate a checked subdivision in longest-edge coordinates to the six-point theorem. -/
namespace Protect4.Midpoint
open TM5

set_option maxHeartbeats 1500000
attribute [local irreducible] phi4 tetScore chart

abbrev Point := Fin 5 → ℝ

noncomputable def points (z : Point) := chart (z 0) (z 1) (z 2) (z 3) (z 4)

def center (z : Point) : Prop :=
  z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0 ∧ (z 4 = 0 ∨ z 4 = 1)

noncomputable def score (p : Fin 4 → Vec3) := tetScore (p 0) (p 1) (p 2) (p 3)
noncomputable def majorant (p : Fin 4 → Vec3) := phi4 (p 0) (p 1) (p 2) (p 3)
noncomputable def area (p : Fin 4 → Vec3) := tetDoubleArea (p 0) (p 1) (p 2) (p 3)
noncomputable def volume6 (p : Fin 4 → Vec3) := tetDet (p 0) (p 1) (p 2) (p 3)
noncomputable def residual (z : Point) : ℝ :=
  majorant (points z) * area (points z)^3 - volume6 (points z)^2

def GoalAt (z : Point) : Prop :=
  Domain (z 0) (z 1) (z 2) (z 3) (z 4) →
    ¬center z → score (points z) < majorant (points z)

theorem of_residual {z : Point} (h : 0 < residual z) : GoalAt z := by
  intro _ _
  unfold residual majorant area volume6 at h
  exact tetScore_lt_of_cubic_area_residual (tetDoubleArea_nonneg (points z 0) (points z 1)
    (points z 2) (points z 3)) le_rfl h

theorem of_area {z : Point} (hk : 0 < height (z 0) (z 1))
    (h : area (points z) < 432 * height (z 0) (z 1)^2 * majorant (points z)) :
    GoalAt z := by
  intro _ _
  have he : sqDist (points z 0) (points z 1) = 4 * height (z 0) (z 1)^2 := first_edge ..
  have hp : 0 < sqDist (points z 0) (points z 1) := by rw [he]; positivity
  apply lt_of_le_of_lt (tetScore_le_area_div_108_edgeSq (c := points z 2) (d := points z 3) hp)
  apply (div_lt_iff₀ (by positivity)).mpr
  rw [he]
  unfold area at h
  linarith only [h]

theorem of_diameter {z : Point} {K : ℝ} (hk : height (z 0) (z 1) ≤ K)
    (hK : 2*K^2 ≤ 1) (h : K < 100 * majorant (points z) * Real.sqrt (1-K^2)) :
    GoalAt z := by
  rintro ⟨huv,_,_,_,_,hL⟩ _
  have hk0 := height_nonneg huv
  have hK0 := hk0.trans hk
  let p := points z
  have hu (i : Fin 4) : (p i).normSq = 1 := chart_unit ..
  have he : sqDist (p 0) (p 1) = 4 * height (z 0) (z 1)^2 := first_edge ..
  have hle : sqDist (p 0) (p 1) ≤ 4*K^2 := by
    rw [he]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk0 hk 2) (by norm_num)
  have hp : 0 < 1-K^2 := by linarith
  have hb : score p ≤ Real.sqrt (4*K^2) / (100 * Real.sqrt (4-4*K^2)) := by
    by_cases hab : p 0 = p 1
    · have hz : tetDet (p 0) (p 1) (p 2) (p 3) = 0 := by simp [hab,tetDet,det3]
      rw [score, tetScore_eq_zero_of_tetDet_eq_zero hz]
      positivity
    have hd : sqDist (p 0) (p 1) ≤ 2 := by linarith
    have hD : ∀ i j, (p 0).dot (p 1) ≤ (p i).dot (p j) →
        sqDist (p i) (p j) ≤ sqDist (p 0) (p 1) := by
      intro i j hij
      rw [sqDist_eq_two_sub_twice_dot (hu i) (hu j), sqDist_eq_two_sub_twice_dot (hu 0) (hu 1)]
      linarith
    obtain ⟨h02,h03,h12,h13,h23⟩ := hL
    have hscore := tetScore_le_sharp_diameter_100 (hu 0) (hu 1) (hu 2) (hu 3)
      (sqDist_pos_of_ne hab) hd (hD 0 2 h02) (hD 1 2 h12) (hD 0 3 h03) (hD 1 3 h13) (hD 2 3 h23)
    have hp' : 0 < 4-4*K^2 := by linarith
    apply (le_div_iff₀ (by positivity : 0 < 100 * Real.sqrt (4-4*K^2))).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_left hle 4)) (by norm_num))
      (tetScore_nonneg ..)).trans (hscore.trans (Real.sqrt_le_sqrt hle))
  apply hb.trans_lt
  rw [show 4-4*K^2 = 4*(1-K^2) by ring, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), Real.sqrt_sq hK0,
    show Real.sqrt 4 = 2 by norm_num]
  apply (div_lt_iff₀ (by positivity : 0 < 100 * (2 * Real.sqrt (1-K^2)))).mpr
  linarith only [h]

def Valid (p : Fin 4 → Vec3) : Prop :=
  score p ≤ majorant p ∧ (score p = majorant p →
    ∀ i j, i ≠ j → (p i).dot (p j) = 0 ∨ (p i).dot (p j) = -1)

theorem center_valid {z : Point} (hc : center z) : Valid (points z) := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hc
  unfold points
  rw [h0,h1,h2,h3]
  rcases h4 with h4 | h4 <;> rw [h4]
  · rw [show chart 0 0 0 0 0 = chart5S 0 0 0 0 0 by
          norm_num [chart, chart5S, height, cosHalf, sinHalf]]
    unfold Valid score majorant
    exact ⟨(tetScore_chart5S_zero.trans phi4_chart5S_zero.symm).le, fun _ => chart5S_zero_dots⟩
  · rw [show chart 0 0 0 0 1 = chart5S 0 0 0 (-1) 0 by
          norm_num [chart, chart5S, height, cosHalf, sinHalf]]
    unfold Valid score majorant
    exact ⟨(tetScore_chart5S_T0.trans phi4_chart5S_T0.symm).le, fun _ => chart5S_T0_dots⟩

def root : Box5 := ⟨NEG_ONE, ONE, NEG_ONE, ONE, ZERO, ONE, NEG_ONE, ONE, NEG_ONE, ONE⟩

theorem mem_root {u v t s w : ℝ} (h : Domain u v t s w) : root.Mem ![u,v,t,s,w] := by
  obtain ⟨hd,ht,hT,hs,hw,_⟩ := h
  have hS := abs_le.mp (hs.trans hT)
  obtain ⟨hw₁,hw₂⟩ := abs_le.mp hw
  intro i
  fin_cases i <;>
    simp [root, Box5.lo, Box5.hi, toReal_zero, toReal_one, toReal_neg_one] <;>
    constructor <;> nlinarith [sq_nonneg u, sq_nonneg v, hS.1, hS.2]

theorem four_point_of_cover (cover : ∀ z, root.Mem z → GoalAt z) : FourPointBound := by
  intro x hu
  obtain ⟨σ,u,v,t,s,w,hd,hg⟩ := exists_chart x hu
  let z : Point := ![u,v,t,s,w]
  have hv : Valid (points z) := by
    by_cases hc : center z
    · exact center_valid hc
    have hs := cover z (mem_root hd) hd hc
    exact ⟨hs.le, fun he => (hs.ne he).elim⟩
  have hp (i : Fin 4) : (points z i).normSq = 1 := chart_unit ..
  have hx (i : Fin 4) : (x (σ i)).normSq = 1 := hu _
  rw [← tetScore_perm x σ, ← phi4_perm x σ,
    tetScore_eq_of_dot_eq (x := fun i => x (σ i)) hx hp hg,
    phi4_eq_of_dot_eq (x := fun i => x (σ i)) hx hp hg]
  refine ⟨hv.1, fun he i j hij => ?_⟩
  have h := hg (σ.symm i) (σ.symm j)
  simp only [Equiv.apply_symm_apply] at h
  rw [h]
  exact hv.2 he _ _ (σ.symm.injective.ne hij)

/-- Each leaf checker must prove its actual geometric assertion. -/
theorem conjecture_of_replay {check : Nat → Box5 → Bool}
    (sound : ∀ tag B, check tag B = true → ∀ z, B.Mem z → GoalAt z)
    {bytes : ByteArray} {depth : Nat} (verified : Bulk.verify check bytes depth root = true) :
    Protect4Conjecture :=
  protect4Conjecture_of_four_point (four_point_of_cover (Bulk.verify_sound sound verified))

end Protect4.Midpoint
