import Mathlib

namespace Protect4

/-!  Algebraic pieces used in the six-point problem.

The first lemma is the three-variable AM--GM inequality in a form that is
particularly convenient for determinant estimates.  We keep the proof
polynomial, so it can later be reused by `ring_nf` and `nlinarith` in the
matrix part of the development.
-/

lemma cube_sub_twenty_seven_mul_nonneg {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ (a + b + c) ^ 3 - 27 * a * b * c := by
  have hs : 0 ≤ a + b + c := by linarith
  have hdiff : 0 ≤ (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by positivity
  have hschur : 0 ≤
      a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2 := by
    positivity
  have h₁ : 0 ≤ (a + b + c) *
      ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) :=
    mul_nonneg hs hdiff
  have h₂ : 0 ≤ 3 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) :=
    mul_nonneg (by norm_num) hschur
  nlinarith

lemma mul_le_cube_mean {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  nlinarith [cube_sub_twenty_seven_mul_nonneg ha hb hc]

lemma mul_le_eight_of_sum_le_six {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c ≤ 6) :
    a * b * c ≤ 8 := by
  have hprod : 27 * (a * b * c) ≤ (a + b + c) ^ 3 :=
    mul_le_cube_mean ha hb hc
  have hsum_nonneg : 0 ≤ a + b + c := by linarith
  have hcube : (a + b + c) ^ 3 ≤ (6 : ℝ) ^ 3 := by
    exact pow_le_pow_left₀ hsum_nonneg hs 3
  nlinarith

/-!  A denominator identity used in the centrally symmetric slice.

For `x=A+U` and `y=A+V`, put `H=(U+V)/2`,
`B=A+H`, and `E=(U-V)^2/2`.  Then `xy=B^2-E/2` and the
sum of reciprocal cubes has the displayed symmetric form.  The
non-vanishing hypotheses are intentionally explicit so the lemma can
be used with `field_simp` in later analytic reductions.
-/

lemma reciprocal_cube_sum_identity {A U V : ℝ}
    (hx : A + U ≠ 0) (hy : A + V ≠ 0) :
    1 / (A + U) ^ 3 + 1 / (A + V) ^ 3 =
      let H := (U + V) / 2
      let B := A + H
      let E := (U - V) ^ 2 / 2
      2 * B * (B ^ 2 + 3 * E / 2) / (B ^ 2 - E / 2) ^ 3 := by
  dsimp
  have hxy : A ^ 2 + A * (U + V) + U * V ≠ 0 := by
    intro h
    have hfac : (A + U) * (A + V) =
        A ^ 2 + A * (U + V) + U * V := by ring
    have hp : (A + U) * (A + V) = 0 := by rw [hfac, h]
    rcases mul_eq_zero.mp hp with hzero | hzero
    · exact hx hzero
    · exact hy hzero
  have hden :
      (A + (U + V) / 2) ^ 2 - ((U - V) ^ 2 / 2) / 2 =
        (A + U) * (A + V) := by ring
  rw [hden]
  field_simp [hx, hy, hxy]
  ring

lemma orthogonal_pair_value :
    (1 : ℝ) / (2 + Real.sqrt 3) ^ 3 +
        1 / (2 + Real.sqrt 3) ^ 3 =
      2 / (2 + Real.sqrt 3) ^ 3 := by
  ring


lemma amgm_equality_of_sum_le_six {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c ≤ 6) (hprod : a * b * c = 8) :
    a = 2 ∧ b = 2 ∧ c = 2 := by
  have hsum0 : 0 ≤ a + b + c := by linarith
  have hcube_lower : 216 ≤ (a + b + c) ^ 3 := by
    have h := mul_le_cube_mean ha hb hc
    rw [hprod] at h
    nlinarith
  have hcube_upper : (a + b + c) ^ 3 ≤ 216 := by
    calc
      (a + b + c) ^ 3 ≤ (6 : ℝ) ^ 3 := pow_le_pow_left₀ hsum0 hs 3
      _ = 216 := by norm_num
  have hfactor :
      (a + b + c - 6) * ((a + b + c) ^ 2 + 6 * (a + b + c) + 36) = 0 := by
    nlinarith [hcube_lower, hcube_upper]
  have hfactor_pos : 0 < (a + b + c) ^ 2 + 6 * (a + b + c) + 36 := by
    nlinarith [sq_nonneg (a + b + c + 3)]
  have hsum : a + b + c = 6 := by
    rcases mul_eq_zero.mp hfactor with hzero | hzero
    · nlinarith
    · nlinarith
  have hident :
      (a + b + c) ^ 3 - 27 * a * b * c =
        ((a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2)) / 2 +
          3 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by
    ring
  have hterm1 : 0 ≤
      ((a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2)) / 2 := by
    positivity
  have hterm2 : 0 ≤
      3 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by
    positivity
  have hzero : (a + b + c) ^ 3 - 27 * a * b * c = 0 := by
    have hprod' : 27 * a * b * c = 216 := by nlinarith [hprod]
    rw [hsum, hprod']
    norm_num
  have hterm1zero :
      ((a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2)) / 2 = 0 := by
    nlinarith [hident, hzero, hterm1, hterm2]
  have hsqsum : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 0 := by
    rw [hsum] at hterm1zero
    nlinarith
  have habsq : (a - b) ^ 2 = 0 := by
    nlinarith only [hsqsum, sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hbcsq : (b - c) ^ 2 = 0 := by
    nlinarith only [hsqsum, sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hab : a = b := by nlinarith [habsq]
  have hbc : b = c := by nlinarith [hbcsq]
  have ha2 : a = 2 := by linarith [hsum, hab, hbc]
  have hb2 : b = 2 := by linarith [hab, ha2]
  have hc2 : c = 2 := by linarith [hbc, hb2]
  exact ⟨ha2, hb2, hc2⟩

end Protect4
