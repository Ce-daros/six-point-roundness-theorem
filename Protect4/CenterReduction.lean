import Mathlib

namespace Protect4

/-! Elementary inequalities used to replace the two common face terms by a
single fourth-root parameter. -/

lemma fourth_root_le_half_add {a b d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hprod : d ≤ (a * b) ^ 2) :
    2 * Real.sqrt (Real.sqrt d) ≤ a + b := by
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hsab : 0 ≤ Real.sqrt (a * b) := Real.sqrt_nonneg _
  have hsd_sq : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt hd
  have hsab_sq : (Real.sqrt (a * b)) ^ 2 = a * b := Real.sq_sqrt hab
  have hroot : Real.sqrt d ≤ a * b := by
    nlinarith [hprod]
  have hnested : Real.sqrt (Real.sqrt d) ≤ Real.sqrt (a * b) :=
    Real.sqrt_le_sqrt hroot
  have hsq_a : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha
  have hsq_b : (Real.sqrt b) ^ 2 = b := Real.sq_sqrt hb
  have hmul : Real.sqrt a * Real.sqrt b = Real.sqrt (a * b) := by
    rw [← Real.sqrt_mul ha]
  have ham : 2 * Real.sqrt (a * b) ≤ a + b := by
    rw [← hmul]
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]
  nlinarith

lemma fourth_root_le_half_add_of_sqrt_bounds {a b d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hprod : Real.sqrt d ≤ a * b) :
    2 * Real.sqrt (Real.sqrt d) ≤ a + b := by
  exact fourth_root_le_half_add ha hb hd (by
    have hs : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt hd
    have hab : 0 ≤ a * b := mul_nonneg ha hb
    have hs0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
    nlinarith)

lemma uv_square_sum {r c d U V : ℝ}
    (hrl : -1 < r) (hrr : r < 1)
    (hc : c = 1 - r ^ 2)
    (hu : U ^ 2 = c + 2 * d / (1 + r))
    (hv : V ^ 2 = c + 2 * d / (1 - r)) :
    U ^ 2 + V ^ 2 = 2 * c + 4 * d / c := by
  have hp : 1 + r ≠ 0 := by linarith
  have hm : 1 - r ≠ 0 := by linarith
  have hcpos : 0 < c := by
    rw [hc]
    nlinarith
  rw [hu, hv]
  field_simp [hp, hm, hcpos.ne']
  rw [hc]
  ring

lemma uv_square_product {r c d U V : ℝ}
    (hrl : -1 < r) (hrr : r < 1)
    (hc : c = 1 - r ^ 2)
    (hu : U ^ 2 = c + 2 * d / (1 + r))
    (hv : V ^ 2 = c + 2 * d / (1 - r)) :
    (U * V) ^ 2 = c ^ 2 + 4 * d + 4 * d ^ 2 / c := by
  have hp : 1 + r ≠ 0 := by linarith
  have hm : 1 - r ≠ 0 := by linarith
  have hcpos : 0 < c := by
    rw [hc]
    nlinarith
  rw [show (U * V) ^ 2 = U ^ 2 * V ^ 2 by ring, hu, hv]
  field_simp [hp, hm, hcpos.ne']
  rw [hc]
  ring

lemma gram_delta_le_c {p q r d : ℝ}
    (hd : d = 1 + 2 * p * q * r - p ^ 2 - q ^ 2 - r ^ 2)
    (hr : r ^ 2 ≤ 1) :
    d ≤ 1 - r ^ 2 := by
  have hc : 0 ≤ 1 - r ^ 2 := by linarith
  have hnon : 0 ≤ (p - q * r) ^ 2 + q ^ 2 * (1 - r ^ 2) := by
    positivity
  rw [hd]
  nlinarith

lemma gram_delta_decomposition (p q r : ℝ) :
    (1 - r ^ 2) -
        (1 + 2 * p * q * r - p ^ 2 - q ^ 2 - r ^ 2) =
      (p - q * r) ^ 2 + q ^ 2 * (1 - r ^ 2) := by
  ring

lemma product_square_lower {c d : ℝ}
    (hd : 0 ≤ d) (hdc : d ≤ c) (hc1 : c ≤ 1) (hcpos : 0 < c) :
    4 * d + 5 * d ^ 2 ≤ c ^ 2 + 4 * d + 4 * d ^ 2 / c := by
  have hdc0 : 0 ≤ c := le_of_lt hcpos
  have hsq : d ^ 2 ≤ c ^ 2 := by
    nlinarith [sq_nonneg (c - d), sq_nonneg (c + d)]
  have hdiv : 4 * d ^ 2 ≤ 4 * d ^ 2 / c := by
    apply (le_div_iff₀ hcpos).2
    nlinarith
  nlinarith

lemma uv_each_square_lower {r c d U V : ℝ}
    (hrl : -1 < r) (hrr : r < 1) (hd : 0 ≤ d)
    (hu : U ^ 2 = c + 2 * d / (1 + r))
    (hv : V ^ 2 = c + 2 * d / (1 - r)) :
    c + d ≤ U ^ 2 ∧ c + d ≤ V ^ 2 := by
  have hp : 0 < 1 + r := by linarith
  have hm : 0 < 1 - r := by linarith
  constructor
  · rw [hu]
    have hterm : d ≤ 2 * d / (1 + r) := by
      apply (le_div_iff₀ hp).2
      nlinarith
    linarith
  · rw [hv]
    have hterm : d ≤ 2 * d / (1 - r) := by
      apply (le_div_iff₀ hm).2
      nlinarith
    linarith

lemma fourth_root_le_sqrt_product {U V L : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hL : 0 ≤ L)
    (hprod : L ≤ (U * V) ^ 2) :
    Real.sqrt (Real.sqrt L) ≤ Real.sqrt (U * V) := by
  have huv : 0 ≤ U * V := mul_nonneg hU hV
  have hsL : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
  have hsL_sq : (Real.sqrt L) ^ 2 = L := Real.sq_sqrt hL
  have hroot : Real.sqrt L ≤ U * V := by
    nlinarith
  exact Real.sqrt_le_sqrt hroot

lemma denominator_product_lower {A U V L : ℝ}
    (hA : 0 ≤ A) (hU : 0 ≤ U) (hV : 0 ≤ V) (hL : 0 ≤ L)
    (hprod : L ≤ (U * V) ^ 2) :
    (A + Real.sqrt (Real.sqrt L)) ^ 2 ≤ (A + U) * (A + V) := by
  have huv : 0 ≤ U * V := mul_nonneg hU hV
  have hroot := fourth_root_le_sqrt_product hU hV hL hprod
  have hR : 0 ≤ Real.sqrt (Real.sqrt L) := Real.sqrt_nonneg _
  have hR_sq : (Real.sqrt (Real.sqrt L)) ^ 2 = Real.sqrt L := by
    rw [Real.sq_sqrt]
    positivity
  have hsum : 2 * Real.sqrt (U * V) ≤ U + V := by
    rw [Real.sqrt_mul hU V]
    have hsqU : (Real.sqrt U) ^ 2 = U := Real.sq_sqrt hU
    have hsqV : (Real.sqrt V) ^ 2 = V := Real.sq_sqrt hV
    nlinarith [sq_nonneg (Real.sqrt U - Real.sqrt V)]
  have hsum' : 2 * Real.sqrt (Real.sqrt L) ≤ U + V := by
    nlinarith
  have hroot_sq : Real.sqrt L ≤ U * V := by
    have hsL : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
    have hsL_sq : (Real.sqrt L) ^ 2 = L := Real.sq_sqrt hL
    nlinarith
  have hterm : 0 ≤ A * (U + V - 2 * Real.sqrt (Real.sqrt L)) := by
    positivity
  have hterm' : 0 ≤ U * V - (Real.sqrt (Real.sqrt L)) ^ 2 := by
    nlinarith
  have hid :
      (A + U) * (A + V) - (A + Real.sqrt (Real.sqrt L)) ^ 2 =
        A * (U + V - 2 * Real.sqrt (Real.sqrt L)) +
          (U * V - (Real.sqrt (Real.sqrt L)) ^ 2) := by ring
  nlinarith

lemma center_reduced_product_lower {r c d U V : ℝ}
    (hrl : -1 < r) (hrr : r < 1)
    (hc : c = 1 - r ^ 2)
    (hd : 0 ≤ d) (hdc : d ≤ c) (hc1 : c ≤ 1)
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hu : U ^ 2 = c + 2 * d / (1 + r))
    (hv : V ^ 2 = c + 2 * d / (1 - r)) :
    (2 * Real.sqrt (Real.sqrt d) +
        Real.sqrt (Real.sqrt (4 * d + 5 * d ^ 2))) ^ 2 ≤
      (2 * Real.sqrt (Real.sqrt d) + U) *
        (2 * Real.sqrt (Real.sqrt d) + V) := by
  have hcpos : 0 < c := by
    rw [hc]
    nlinarith
  have hL : 0 ≤ 4 * d + 5 * d ^ 2 := by positivity
  have hsqprod := uv_square_product hrl hrr hc hu hv
  have hlow := product_square_lower hd hdc hc1 hcpos
  have hprod : 4 * d + 5 * d ^ 2 ≤ (U * V) ^ 2 := by
    nlinarith
  exact denominator_product_lower (by positivity) hU hV hL hprod

end Protect4
