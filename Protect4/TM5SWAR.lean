import Protect4.FiveDimChart
import Protect4.LocalMinorant
import Protect4.TM5Kernel

/-! SWAR-accelerated pure-kernel 5-variable Taylor model engine (`K = 2, 3, 4`) using
degree-guarded mixed-radix Kronecker packing into a single `Nat` (`SW = 176`, `B_SHIFT = 50`,
`L1_CAP = 2^84`), 3-multiplication Karatsuba sign-split `(pos, neg)` arithmetic, O(1) horizontal
degree-L1 norms via `onesDeg`, O(1) constant-shift bitwise `restrictHalf`, concave secant `sqrt`
minorants, division-free `Φ · N_sec³ - D² > 0` pruning, and `MIv`-only fast cut support.

All computational arithmetic uses pure kernel-checked `Nat` operations (zero `Float`, zero
`native_decide`, zero `sorry`, only standard Lean axioms `[propext, Classical.choice, Quot.sound]`).
-/

namespace Protect4.TM5SWAR

open Protect4 Protect4.TM5

/-! ### 1. Analytic Lemmas (Concave Secant, Division-Free Cut, `N / (108 L)`, `K = 4` Taylor) -/

/-- Concave secant lower bound for `Real.sqrt` on `[a, b]` (valid down to `a = 0`, `0 < b`):
`0 ≤ √a + (t - a) / (√a + √b) ≤ √t`. -/
theorem sqrt_secant_le {a b t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htb : t ≤ b) (hb : 0 < b) :
    0 ≤ Real.sqrt a + (t - a) / (Real.sqrt a + Real.sqrt b) ∧
    Real.sqrt a + (t - a) / (Real.sqrt a + Real.sqrt b) ≤ Real.sqrt t := by
  have ht : 0 ≤ t := ha.trans hat
  have hsa : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have hst : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hden : 0 < Real.sqrt a + Real.sqrt b := by linarith only [hsa, hsb]
  have hta : 0 ≤ t - a := sub_nonneg.mpr hat
  have hs_at : Real.sqrt a ≤ Real.sqrt t := Real.sqrt_le_sqrt hat
  have hs_tb : Real.sqrt t ≤ Real.sqrt b := Real.sqrt_le_sqrt htb
  refine ⟨add_nonneg hsa (div_nonneg hta hden.le), ?_⟩
  have hdiff : t - a = (Real.sqrt t - Real.sqrt a) * (Real.sqrt t + Real.sqrt a) := by
    have h1 := Real.sq_sqrt ht
    have h2 := Real.sq_sqrt ha
    nlinarith only [h1, h2]
  have hfrac : (t - a) / (Real.sqrt a + Real.sqrt b) ≤ Real.sqrt t - Real.sqrt a := by
    rw [div_le_iff₀ hden, hdiff]
    have h1 : 0 ≤ Real.sqrt t - Real.sqrt a := sub_nonneg.mpr hs_at
    have h2 : Real.sqrt t + Real.sqrt a ≤ Real.sqrt a + Real.sqrt b := by linarith only [hs_tb]
    nlinarith only [h1, h2]
  linarith only [hfrac]

/-- Division-free strict upper bound (assuming `0 ≤ N_sub`): if `0 ≤ N_sub ≤ N` and
`0 < Φ · N_sub³ - D²`, then `tetScore a b c d < Φ`. -/
theorem tetScore_lt_of_nonneg_mul_cube_sub_pos {a b c d : Vec3} {Φ N_sub : ℝ}
    (hN0 : 0 ≤ N_sub) (hNle : N_sub ≤ tetDoubleArea a b c d)
    (hpos : 0 < Φ * N_sub ^ 3 - tetDet a b c d ^ 2) :
    tetScore a b c d < Φ := by
  have hD2 : 0 ≤ tetDet a b c d ^ 2 := sq_nonneg _
  have hprod : 0 < Φ * N_sub ^ 3 := by linarith only [hpos, hD2]
  have hNpos : 0 < N_sub := by
    rcases hN0.eq_or_lt with h0 | hp
    · rw [← h0] at hprod; norm_num at hprod
    · exact hp
  have hApos : 0 < tetDoubleArea a b c d := lt_of_lt_of_le hNpos hNle
  have hcube : N_sub ^ 3 ≤ tetDoubleArea a b c d ^ 3 := pow_le_pow_left₀ hN0 hNle 3
  have h1 : tetScore a b c d ≤ tetDet a b c d ^ 2 / N_sub ^ 3 :=
    tetScore_le_div_subArea_cube hNpos hNle
  have h2 : tetDet a b c d ^ 2 / N_sub ^ 3 < Φ := by
    rw [div_lt_iff₀ (pow_pos hNpos 3)]
    linarith only [hpos]
  exact lt_of_le_of_lt h1 h2

/-- Division-free strict upper bound (assuming `0 ≤ Φ`, with NO nonnegativity requirement on
`N_sub`): if `0 ≤ Φ`, `N_sub ≤ N`, and `0 < Φ · N_sub³ - D²`, then `tetScore a b c d < Φ`. -/
theorem tetScore_lt_of_mul_cube_sub_pos {a b c d : Vec3} {Φ N_sub : ℝ}
    (hΦ : 0 ≤ Φ) (hNle : N_sub ≤ tetDoubleArea a b c d)
    (hpos : 0 < Φ * N_sub ^ 3 - tetDet a b c d ^ 2) :
    tetScore a b c d < Φ := by
  have hN0 : 0 ≤ N_sub := by
    by_contra hneg
    have hlt : N_sub < 0 := lt_of_not_ge hneg
    have hcube : N_sub ^ 3 ≤ 0 := by nlinarith only [hlt, sq_nonneg N_sub]
    have hmul : Φ * N_sub ^ 3 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hΦ hcube
    have hD2 : 0 ≤ tetDet a b c d ^ 2 := sq_nonneg _
    linarith only [hpos, hmul, hD2]
  exact tetScore_lt_of_nonneg_mul_cube_sub_pos hN0 hNle hpos

/-- Direct area/edge upper bound corollary of `one_hundred_eight_edge_det_sq_le_area_pow_four`:
if `0 < L_{ab}`, then `tetScore a b c d ≤ N / (108 · L_{ab})`. -/
theorem tetScore_le_area_div_108_edge {a b c d : Vec3} (hL : 0 < sqDist a b) :
    tetScore a b c d ≤ tetDoubleArea a b c d / (108 * sqDist a b) := by
  let A := tetDoubleArea a b c d
  let D := tetDet a b c d
  have hA : 0 ≤ A := tetDoubleArea_nonneg a b c d
  change D ^ 2 / A ^ 3 ≤ A / (108 * sqDist a b)
  rcases hA.eq_or_lt with h0 | hApos
  · rw [← h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
      zero_div, le_refl]
  · rw [div_le_div_iff₀ (pow_pos hApos 3) (by positivity)]
    have h108 := one_hundred_eight_edge_det_sq_le_area_pow_four a b c d
    change 108 * sqDist a b * D ^ 2 ≤ A ^ 4 at h108
    nlinarith only [h108]

/-! #### `K = 4` Exact Monotone Endpoint Taylor Remainder Bounds -/

/-- Degree-4 Taylor polynomial of `t⁻¹` around `m`. -/
noncomputable def invT4 (m t : ℝ) : ℝ :=
  m⁻¹ - (t - m) / m ^ 2 + (t - m) ^ 2 / m ^ 3 - (t - m) ^ 3 / m ^ 4 + (t - m) ^ 4 / m ^ 5

/-- Degree-4 Taylor polynomial of `(t⁻¹)³` around `m`. -/
noncomputable def invCubeT4 (m t : ℝ) : ℝ :=
  m⁻¹ ^ 3 - 3 * (t - m) / m ^ 4 + 6 * (t - m) ^ 2 / m ^ 5 -
    10 * (t - m) ^ 3 / m ^ 6 + 15 * (t - m) ^ 4 / m ^ 7

/-- Degree-4 Taylor polynomial of `Real.sqrt t` around `m`. -/
noncomputable def sqrtT4 (m t : ℝ) : ℝ :=
  let sm := Real.sqrt m
  sm + (t - m) / (2 * sm) - (t - m) ^ 2 / (8 * sm * m) +
    (t - m) ^ 3 / (16 * sm * m ^ 2) - 5 * (t - m) ^ 4 / (128 * sm * m ^ 3)

private lemma inv_sub_invT4_eq {m t : ℝ} (hm : m ≠ 0) (ht : t ≠ 0) :
    t⁻¹ - invT4 m t = -((t - m) ^ 5 / (m ^ 5 * t)) := by
  dsimp [invT4]
  field_simp [hm, ht]
  ring

/-- Exact monotone endpoint bounds for the `K = 4` Taylor remainder of `t⁻¹` on `[a, b]`
(`0 < a ≤ m ≤ b`): `r₄(b) ≤ r₄(t) ≤ r₄(a)`. -/
theorem inv_sub_invT4_bounds {a b m t : ℝ}
    (ha : 0 < a) (ham : a ≤ m) (hmb : m ≤ b) (hat : a ≤ t) (htb : t ≤ b) :
    b⁻¹ - invT4 m b ≤ t⁻¹ - invT4 m t ∧ t⁻¹ - invT4 m t ≤ a⁻¹ - invT4 m a := by
  have hm : 0 < m := lt_of_lt_of_le ha ham
  have ht : 0 < t := lt_of_lt_of_le ha hat
  have hb : 0 < b := lt_of_lt_of_le ht htb
  rw [inv_sub_invT4_eq hm.ne' hb.ne', inv_sub_invT4_eq hm.ne' ht.ne',
    inv_sub_invT4_eq hm.ne' ha.ne']
  have hb_neg : -((b - m) ^ 5 / (m ^ 5 * b)) ≤ 0 := by
    have : 0 ≤ (b - m) ^ 5 / (m ^ 5 * b) :=
      div_nonneg (pow_nonneg (sub_nonneg.mpr hmb) 5) (by positivity)
    linarith only [this]
  have ha_pos : 0 ≤ -((a - m) ^ 5 / (m ^ 5 * a)) := by
    have heq : -((a - m) ^ 5 / (m ^ 5 * a)) = (m - a) ^ 5 / (m ^ 5 * a) := by ring
    rw [heq]; exact div_nonneg (pow_nonneg (sub_nonneg.mpr ham) 5) (by positivity)
  constructor
  · by_cases htm : t ≤ m
    · have ht_pos : 0 ≤ -((t - m) ^ 5 / (m ^ 5 * t)) := by
        have heq : -((t - m) ^ 5 / (m ^ 5 * t)) = (m - t) ^ 5 / (m ^ 5 * t) := by ring
        rw [heq]; exact div_nonneg (pow_nonneg (sub_nonneg.mpr htm) 5) (by positivity)
      linarith only [hb_neg, ht_pos]
    · have hge : m ≤ t := le_of_not_ge htm
      have hdecomp (x : ℝ) (hx : x ≠ 0) :
          (x - m) ^ 5 / (m ^ 5 * x) = (1 - m / x) * (x - m) ^ 4 / m ^ 5 := by
        field_simp [hm.ne', hx]
      have hratio : 1 - m / t ≤ 1 - m / b := by
        have : m / b ≤ m / t := div_le_div_of_nonneg_left hm.le ht htb
        linarith only [this]
      have hrt : 0 ≤ 1 - m / t := by
        have : m / t ≤ 1 := (div_le_one ht).mpr hge
        linarith only [this]
      have hdt : 0 ≤ t - m := sub_nonneg.mpr hge
      have hdm : t - m ≤ b - m := by linarith only [htb]
      have hle : (t - m) ^ 5 / (m ^ 5 * t) ≤ (b - m) ^ 5 / (m ^ 5 * b) := by
        rw [hdecomp t ht.ne', hdecomp b hb.ne']
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul hratio (pow_le_pow_left₀ hdt hdm 4) (by positivity) (hrt.trans hratio)
      linarith only [hle]
  · by_cases htm : t ≤ m
    · have ht_eq : -((t - m) ^ 5 / (m ^ 5 * t)) = (m - t) ^ 5 / (m ^ 5 * t) := by ring
      have ha_eq : -((a - m) ^ 5 / (m ^ 5 * a)) = (m - a) ^ 5 / (m ^ 5 * a) := by ring
      rw [ht_eq, ha_eq]
      exact div_le_div₀ (pow_nonneg (sub_nonneg.mpr ham) 5)
        (pow_le_pow_left₀ (sub_nonneg.mpr htm) (by linarith only [hat]) 5)
        (by positivity) (mul_le_mul_of_nonneg_left hat (by positivity))
    · have hge : m ≤ t := le_of_not_ge htm
      have ht_neg : -((t - m) ^ 5 / (m ^ 5 * t)) ≤ 0 := by
        have : 0 ≤ (t - m) ^ 5 / (m ^ 5 * t) :=
          div_nonneg (pow_nonneg (sub_nonneg.mpr hge) 5) (by positivity)
        linarith only [this]
      linarith only [ht_neg, ha_pos]

private lemma invCube_sub_invCubeT4_eq {m t : ℝ} (hm : m ≠ 0) (ht : t ≠ 0) :
    t⁻¹ ^ 3 - invCubeT4 m t =
      -((t - m) ^ 5 * (m ^ 2 + 5 * m * t + 15 * t ^ 2) / (m ^ 7 * t ^ 3)) := by
  dsimp [invCubeT4]
  field_simp [hm, ht]
  ring

/-- Exact monotone endpoint bounds for the `K = 4` Taylor remainder of `(t⁻¹)³` on `[a, b]`
(`0 < a ≤ m ≤ b`): `r₄(b) ≤ r₄(t) ≤ r₄(a)`. -/
theorem invCube_sub_invCubeT4_bounds {a b m t : ℝ}
    (ha : 0 < a) (ham : a ≤ m) (hmb : m ≤ b) (hat : a ≤ t) (htb : t ≤ b) :
    b⁻¹ ^ 3 - invCubeT4 m b ≤ t⁻¹ ^ 3 - invCubeT4 m t ∧
    t⁻¹ ^ 3 - invCubeT4 m t ≤ a⁻¹ ^ 3 - invCubeT4 m a := by
  have hm : 0 < m := lt_of_lt_of_le ha ham
  have ht : 0 < t := lt_of_lt_of_le ha hat
  have hb : 0 < b := lt_of_lt_of_le ht htb
  rw [invCube_sub_invCubeT4_eq hm.ne' hb.ne', invCube_sub_invCubeT4_eq hm.ne' ht.ne',
    invCube_sub_invCubeT4_eq hm.ne' ha.ne']
  have hb_neg : -((b - m) ^ 5 * (m ^ 2 + 5 * m * b + 15 * b ^ 2) / (m ^ 7 * b ^ 3)) ≤ 0 := by
    have : 0 ≤ (b - m) ^ 5 * (m ^ 2 + 5 * m * b + 15 * b ^ 2) / (m ^ 7 * b ^ 3) :=
      div_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hmb) 5) (by positivity)) (by positivity)
    linarith only [this]
  have ha_pos : 0 ≤ -((a - m) ^ 5 * (m ^ 2 + 5 * m * a + 15 * a ^ 2) / (m ^ 7 * a ^ 3)) := by
    have heq : -((a - m) ^ 5 * (m ^ 2 + 5 * m * a + 15 * a ^ 2) / (m ^ 7 * a ^ 3)) =
        (m - a) ^ 5 * (m ^ 2 + 5 * m * a + 15 * a ^ 2) / (m ^ 7 * a ^ 3) := by ring
    rw [heq]
    exact div_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr ham) 5) (by positivity))
      (by positivity)
  constructor
  · by_cases htm : t ≤ m
    · have ht_pos : 0 ≤ -((t - m) ^ 5 * (m ^ 2 + 5 * m * t + 15 * t ^ 2) / (m ^ 7 * t ^ 3)) := by
        have heq : -((t - m) ^ 5 * (m ^ 2 + 5 * m * t + 15 * t ^ 2) / (m ^ 7 * t ^ 3)) =
            (m - t) ^ 5 * (m ^ 2 + 5 * m * t + 15 * t ^ 2) / (m ^ 7 * t ^ 3) := by ring
        rw [heq]
        exact div_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr htm) 5) (by positivity))
          (by positivity)
      linarith only [hb_neg, ht_pos]
    · have hge : m ≤ t := le_of_not_ge htm
      have hdecomp (x : ℝ) (hx : x ≠ 0) :
          (x - m) ^ 5 * (m ^ 2 + 5 * m * x + 15 * x ^ 2) / (m ^ 7 * x ^ 3) =
            (m ^ 2 * (1 - m / x) ^ 3 * (x - m) ^ 2 +
              5 * m * (1 - m / x) ^ 2 * (x - m) ^ 3 +
              15 * (1 - m / x) * (x - m) ^ 4) / m ^ 7 := by
        field_simp [hm.ne', hx]
      have hratio : 1 - m / t ≤ 1 - m / b := by
        have : m / b ≤ m / t := div_le_div_of_nonneg_left hm.le ht htb
        linarith only [this]
      have hrt : 0 ≤ 1 - m / t := by
        have : m / t ≤ 1 := (div_le_one ht).mpr hge
        linarith only [this]
      have hrb : 0 ≤ 1 - m / b := hrt.trans hratio
      have hdm : t - m ≤ b - m := by linarith only [htb]
      have hdt : 0 ≤ t - m := sub_nonneg.mpr hge
      have hle : (t - m) ^ 5 * (m ^ 2 + 5 * m * t + 15 * t ^ 2) / (m ^ 7 * t ^ 3) ≤
          (b - m) ^ 5 * (m ^ 2 + 5 * m * b + 15 * b ^ 2) / (m ^ 7 * b ^ 3) := by
        rw [hdecomp t ht.ne', hdecomp b hb.ne']
        apply div_le_div_of_nonneg_right _ (by positivity)
        have h1 : m ^ 2 * (1 - m / t) ^ 3 * (t - m) ^ 2 ≤
            m ^ 2 * (1 - m / b) ^ 3 * (b - m) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrt hratio 3) (by positivity))
            (pow_le_pow_left₀ hdt hdm 2) (by positivity) (by positivity)
        have h2 : 5 * m * (1 - m / t) ^ 2 * (t - m) ^ 3 ≤
            5 * m * (1 - m / b) ^ 2 * (b - m) ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrt hratio 2) (by positivity))
            (pow_le_pow_left₀ hdt hdm 3) (by positivity) (by positivity)
        have h3 : 15 * (1 - m / t) * (t - m) ^ 4 ≤ 15 * (1 - m / b) * (b - m) ^ 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hratio (by norm_num))
            (pow_le_pow_left₀ hdt hdm 4) (by positivity) (by positivity)
        linarith only [h1, h2, h3]
      linarith only [hle]
  · by_cases htm : t ≤ m
    · have hdecomp (x : ℝ) (hx : x ≠ 0) :
          -((x - m) ^ 5 * (m ^ 2 + 5 * m * x + 15 * x ^ 2) / (m ^ 7 * x ^ 3)) =
            (m - x) ^ 5 * (m ^ 2 / x ^ 3 + 5 * m / x ^ 2 + 15 / x) / m ^ 7 := by
        field_simp [hm.ne', hx]; ring
      rw [hdecomp t ht.ne', hdecomp a ha.ne']
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h1 : (m - t) ^ 5 ≤ (m - a) ^ 5 :=
        pow_le_pow_left₀ (sub_nonneg.mpr htm) (by linarith only [hat]) 5
      have h2 : m ^ 2 / t ^ 3 + 5 * m / t ^ 2 + 15 / t ≤
          m ^ 2 / a ^ 3 + 5 * m / a ^ 2 + 15 / a := by
        have ha1 : m ^ 2 / t ^ 3 ≤ m ^ 2 / a ^ 3 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ ha.le hat 3)
        have ha2 : 5 * m / t ^ 2 ≤ 5 * m / a ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ ha.le hat 2)
        have ha3 : 15 / t ≤ 15 / a := div_le_div_of_nonneg_left (by norm_num) ha hat
        linarith only [ha1, ha2, ha3]
      exact mul_le_mul h1 h2 (by positivity) (pow_nonneg (sub_nonneg.mpr ham) 5)
    · have hge : m ≤ t := le_of_not_ge htm
      have ht_neg : -((t - m) ^ 5 * (m ^ 2 + 5 * m * t + 15 * t ^ 2) / (m ^ 7 * t ^ 3)) ≤ 0 := by
        have : 0 ≤ (t - m) ^ 5 * (m ^ 2 + 5 * m * t + 15 * t ^ 2) / (m ^ 7 * t ^ 3) :=
          div_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hge) 5) (by positivity))
            (by positivity)
        linarith only [this]
      linarith only [ht_neg, ha_pos]

private lemma sqrt_sub_sqrtT4_eq {m t : ℝ} (hm : 0 < m) (ht : 0 ≤ t) :
    Real.sqrt t - sqrtT4 m t =
      (Real.sqrt t - Real.sqrt m) ^ 5 *
        (5 * Real.sqrt t ^ 3 + 25 * Real.sqrt t ^ 2 * Real.sqrt m +
          47 * Real.sqrt t * Real.sqrt m ^ 2 + 35 * Real.sqrt m ^ 3) /
        (128 * Real.sqrt m ^ 7) := by
  let sm := Real.sqrt m
  let st := Real.sqrt t
  have hsm : 0 < sm := Real.sqrt_pos.2 hm
  have hsm2 : sm ^ 2 = m := Real.sq_sqrt hm.le
  have hst2 : st ^ 2 = t := Real.sq_sqrt ht
  change st - (sm + (t - m) / (2 * sm) - (t - m) ^ 2 / (8 * sm * m) +
    (t - m) ^ 3 / (16 * sm * m ^ 2) - 5 * (t - m) ^ 4 / (128 * sm * m ^ 3)) =
    (st - sm) ^ 5 * (5 * st ^ 3 + 25 * st ^ 2 * sm + 47 * st * sm ^ 2 + 35 * sm ^ 3) /
      (128 * sm ^ 7)
  rw [← hsm2, ← hst2]
  field_simp [hsm.ne']
  ring

/-- Exact monotone endpoint bounds for the `K = 4` Taylor remainder of `Real.sqrt` on `[a, b]`
(valid down to `a = 0`): `r₄(a) ≤ r₄(t) ≤ r₄(b)`. -/
theorem sqrt_sub_sqrtT4_bounds {a b m t : ℝ}
    (ha : 0 ≤ a) (hm : 0 < m) (ham : a ≤ m) (hmb : m ≤ b) (hat : a ≤ t) (htb : t ≤ b) :
    Real.sqrt a - sqrtT4 m a ≤ Real.sqrt t - sqrtT4 m t ∧
    Real.sqrt t - sqrtT4 m t ≤ Real.sqrt b - sqrtT4 m b := by
  have ht : 0 ≤ t := ha.trans hat
  have hb : 0 ≤ b := ht.trans htb
  rw [sqrt_sub_sqrtT4_eq hm ha, sqrt_sub_sqrtT4_eq hm ht, sqrt_sub_sqrtT4_eq hm hb]
  let sm := Real.sqrt m; let sa := Real.sqrt a; let st := Real.sqrt t; let sb := Real.sqrt b
  have hsm : 0 < sm := Real.sqrt_pos.2 hm
  have hsa : 0 ≤ sa := Real.sqrt_nonneg a
  have hst : 0 ≤ st := Real.sqrt_nonneg t
  have hsb : 0 ≤ sb := Real.sqrt_nonneg b
  have hs_am : sa ≤ sm := Real.sqrt_le_sqrt ham
  have hs_mb : sm ≤ sb := Real.sqrt_le_sqrt hmb
  have hs_at : sa ≤ st := Real.sqrt_le_sqrt hat
  have hs_tb : st ≤ sb := Real.sqrt_le_sqrt htb
  have hden : 0 < 128 * sm ^ 7 := by positivity
  let Q (x : ℝ) : ℝ := 5 * x ^ 3 + 25 * x ^ 2 * sm + 47 * x * sm ^ 2 + 35 * sm ^ 3
  have hQa_le_0 : (sa - sm) ^ 5 * Q sa ≤ 0 := by
    have h1 : (sa - sm) ^ 5 ≤ 0 := by
      have hle : sa - sm ≤ 0 := by linarith only [hs_am]
      have h4 : 0 ≤ (sa - sm) ^ 4 := by positivity
      nlinarith only [hle, h4]
    exact mul_nonpos_of_nonpos_of_nonneg h1 (by dsimp [Q]; positivity)
  have hQb_ge_0 : 0 ≤ (sb - sm) ^ 5 * Q sb :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr hs_mb) 5) (by dsimp [Q]; positivity)
  constructor <;> apply div_le_div_of_nonneg_right _ hden.le
  · by_cases htm : st ≤ sm
    · -- Write `p = sm - st ≥ 0`, `q = st - sa ≥ 0`, `r = sa ≥ 0`, so `sm = p + q + r`.
      let p := sm - st
      let q := st - sa
      let r := sa
      have hp : 0 ≤ p := sub_nonneg.mpr htm
      have hq : 0 ≤ q := sub_nonneg.mpr hs_at
      have hr : 0 ≤ r := hsa
      have hid :
          (st - sm) ^ 5 * Q st - (sa - sm) ^ 5 * Q sa =
          q * (128 * p ^ 7 + 756 * p ^ 6 * q + 616 * p ^ 6 * r +
            1848 * p ^ 5 * q ^ 2 + 2856 * p ^ 5 * q * r + 1008 * p ^ 5 * r ^ 2 +
            2450 * p ^ 4 * q ^ 3 + 5320 * p ^ 4 * q ^ 2 * r +
            3360 * p ^ 4 * q * r ^ 2 + 560 * p ^ 4 * r ^ 3 +
            1960 * p ^ 3 * q ^ 4 + 5320 * p ^ 3 * q ^ 3 * r +
            4480 * p ^ 3 * q ^ 2 * r ^ 2 + 1120 * p ^ 3 * q * r ^ 3 +
            980 * p ^ 2 * q ^ 5 + 3192 * p ^ 2 * q ^ 4 * r +
            3360 * p ^ 2 * q ^ 3 * r ^ 2 + 1120 * p ^ 2 * q ^ 2 * r ^ 3 +
            280 * p * q ^ 6 + 1064 * p * q ^ 5 * r +
            1344 * p * q ^ 4 * r ^ 2 + 560 * p * q ^ 3 * r ^ 3 +
            35 * q ^ 7 + 152 * q ^ 6 * r + 224 * q ^ 5 * r ^ 2 + 112 * q ^ 4 * r ^ 3) := by
        dsimp [Q, p, q, r]; ring
      have hge : 0 ≤ q * (128 * p ^ 7 + 756 * p ^ 6 * q + 616 * p ^ 6 * r +
            1848 * p ^ 5 * q ^ 2 + 2856 * p ^ 5 * q * r + 1008 * p ^ 5 * r ^ 2 +
            2450 * p ^ 4 * q ^ 3 + 5320 * p ^ 4 * q ^ 2 * r +
            3360 * p ^ 4 * q * r ^ 2 + 560 * p ^ 4 * r ^ 3 +
            1960 * p ^ 3 * q ^ 4 + 5320 * p ^ 3 * q ^ 3 * r +
            4480 * p ^ 3 * q ^ 2 * r ^ 2 + 1120 * p ^ 3 * q * r ^ 3 +
            980 * p ^ 2 * q ^ 5 + 3192 * p ^ 2 * q ^ 4 * r +
            3360 * p ^ 2 * q ^ 3 * r ^ 2 + 1120 * p ^ 2 * q ^ 2 * r ^ 3 +
            280 * p * q ^ 6 + 1064 * p * q ^ 5 * r +
            1344 * p * q ^ 4 * r ^ 2 + 560 * p * q ^ 3 * r ^ 3 +
            35 * q ^ 7 + 152 * q ^ 6 * r + 224 * q ^ 5 * r ^ 2 + 112 * q ^ 4 * r ^ 3) := by
        positivity
      linarith only [hid, hge]
    · have hge : sm ≤ st := le_of_not_ge htm
      have hpos : 0 ≤ (st - sm) ^ 5 * Q st :=
        mul_nonneg (pow_nonneg (sub_nonneg.mpr hge) 5) (by dsimp [Q]; positivity)
      linarith only [hQa_le_0, hpos]
  · by_cases htm : st ≤ sm
    · have hneg : (st - sm) ^ 5 * Q st ≤ 0 := by
        have h1 : (st - sm) ^ 5 ≤ 0 := by
          have hle : st - sm ≤ 0 := by linarith only [htm]
          have h4 : 0 ≤ (st - sm) ^ 4 := by positivity
          nlinarith only [hle, h4]
        exact mul_nonpos_of_nonpos_of_nonneg h1 (by dsimp [Q]; positivity)
      linarith only [hneg, hQb_ge_0]
    · have hge : sm ≤ st := le_of_not_ge htm
      have h5 : (st - sm) ^ 5 ≤ (sb - sm) ^ 5 :=
        pow_le_pow_left₀ (sub_nonneg.mpr hge) (by linarith only [hs_tb]) 5
      have hQle : Q st ≤ Q sb := by
        dsimp [Q]
        have h3 : st ^ 3 ≤ sb ^ 3 := pow_le_pow_left₀ hst hs_tb 3
        have h2 : st ^ 2 ≤ sb ^ 2 := pow_le_pow_left₀ hst hs_tb 2
        nlinarith only [h3, h2, hs_tb, hsm]
      have hQst : 0 ≤ Q st := by dsimp [Q]; positivity
      exact mul_le_mul h5 hQle hQst (by positivity)

/-! #### Extra `MIv` & `Box5` Helpers for Fast `MIv`-Only Cut Pruning -/

/-- Interval enclosure of box coordinate `i`. -/
@[inline] def boxCoordIv (B : Box5) (i : Fin 5) : MIv :=
  MIv.mkChecked (B.lo i) (B.hi i) true

lemma boxCoordIv_sound {B : Box5} {x : Fin 5 → ℝ} (hx : B.Mem x) (i : Fin 5) :
    (boxCoordIv B i).Mem (x i) := by
  intro hok
  simp only [boxCoordIv, MIv.mkChecked, Bool.true_and, Bool.and_eq_true] at hok
  exact ⟨hok.1.1, hok.1.2, (hx i).1, (hx i).2⟩

/-- Interval minimum `min I J`. -/
@[inline] def ivMin (I J : MIv) : MIv :=
  if I.ok && J.ok then MIv.mkChecked (min I.lo J.lo) (min I.hi J.hi) true else MIv.top

lemma ivMin_sound {I J : MIv} {x y : ℝ} (hI : I.Mem x) (hJ : J.Mem y) :
    (ivMin I J).Mem (min x y) := by
  intro hok
  unfold ivMin at hok ⊢
  split_ifs at hok ⊢ with h1
  · simp only [Bool.and_eq_true] at h1
    rcases hI h1.1 with ⟨_, _, hIlo, hIhi⟩
    rcases hJ h1.2 with ⟨_, _, hJlo, hJhi⟩
    simp only [MIv.mkChecked, Bool.true_and, Bool.and_eq_true] at hok ⊢
    refine ⟨hok.1.1, hok.1.2, ?_, ?_⟩
    · exact le_min ((toReal_mono (Nat.min_le_left _ _)).trans hIlo)
        ((toReal_mono (Nat.min_le_right _ _)).trans hJlo)
    · exact le_min (min_le_left _ _ |>.trans hIhi) (min_le_right _ _ |>.trans hJhi) |> fun _ =>
        by
          by_cases h : I.hi ≤ J.hi
          · rw [Nat.min_eq_left h]; exact (min_le_left x y).trans hIhi
          · rw [Nat.min_eq_right (Nat.le_of_not_ge h)]; exact (min_le_right x y).trans hJhi
  · simp [MIv.top] at hok

/-- Interval division `I / J` via `I.mul J.inv`. -/
@[inline] def ivDiv (I J : MIv) : MIv := I.mul J.inv

lemma ivDiv_sound {I J : MIv} {x y : ℝ} (hI : I.Mem x) (hJ : J.Mem y) :
    (ivDiv I J).Mem (x / y) := by
  rw [div_eq_mul_inv]
  exact MIv.mul_sound hI (MIv.inv_sound hJ)

/-- Interval cube `I^3` via `I.mul I.sq`. -/
@[inline] def ivCube (I : MIv) : MIv := I.mul I.sq

lemma ivCube_sound {I : MIv} {x : ℝ} (hI : I.Mem x) : (ivCube I).Mem (x ^ 3) := by
  have h : x ^ 3 = x * x ^ 2 := by ring
  rw [h]
  exact MIv.mul_sound hI (MIv.sq_sound hI)

/-! ### 2. Parametric SWAR Bit-Packing Primitives (`SW = 176`, `B_SHIFT = 50`, `L1_CAP = 2^84`) -/

/-- Bit width of each packed coefficient slot (`176 = 175 + 1` guard bit). -/
abbrev SW : Nat := 176

/-- Value bit width below the guard bit (`175` bits). -/
abbrev SW1 : Nat := 175

/-- Fixed-point fractional shift (`50` bits, identical to `Protect4.TM5.SHIFT`). -/
abbrev B_SHIFT : Nat := 50

/-- Bits retained per slot after right-shifting by `B_SHIFT` (`126` bits). -/
abbrev KEEP_BITS : Nat := 126

/-- Guard-bit value `2^175`. -/
def SW_HALF : Nat := Nat.shiftLeft 1 SW1

/-- Full-slot mask `2^176 - 1`. -/
def ALL_SLOT : Nat := Nat.sub (Nat.shiftLeft 1 SW) 1

/-- Total L1 norm cap `2^84` (`(2^84)^2 = 2^168 < 2^175 = SW_HALF`). -/
abbrev L1_CAP : Nat := 19342813113834066795298816

private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private lemma nat_land_eq (a b : Nat) : Nat.land a b = a &&& b := rfl
private lemma nat_lor_eq (a b : Nat) : Nat.lor a b = a ||| b := rfl
private lemma nat_shl_eq (a k : Nat) : Nat.shiftLeft a k = a * 2 ^ k := by
  change a <<< k = a * 2 ^ k; exact Nat.shiftLeft_eq a k
private lemma nat_shr_eq (a k : Nat) : Nat.shiftRight a k = a / 2 ^ k := by
  change a >>> k = a / 2 ^ k; exact Nat.shiftRight_eq_div_pow a k

private lemma SW_HALF_eq : SW_HALF = 2 ^ SW1 := by
  rw [SW_HALF, nat_shl_eq, one_mul]

private lemma ALL_SLOT_eq : ALL_SLOT = 2 ^ SW - 1 := by
  rw [ALL_SLOT, nat_sub_eq, nat_shl_eq, one_mul]

/-- Extract the `s`-th `SW`-bit unsigned slot from a packed `Nat`. -/
@[inline] def slot (x s : Nat) : Nat :=
  Nat.land (Nat.shiftRight x (Nat.mul s SW)) ALL_SLOT

lemma slot_eq_div_mod (x s : Nat) : slot x s = (x / 2 ^ (s * SW)) % 2 ^ SW := by
  rw [slot, nat_land_eq, nat_shr_eq, nat_mul_eq, ALL_SLOT_eq]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]

lemma slot_lt (x s : Nat) : slot x s < 2 ^ SW := by
  rw [slot_eq_div_mod]; exact Nat.mod_lt _ (by positivity)

lemma testBit_slot (x s j : Nat) :
    (slot x s).testBit j = (decide (j < SW) && x.testBit (s * SW + j)) := by
  rw [slot_eq_div_mod, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm (s * SW) j]

lemma slot_zero (s : Nat) : slot 0 s = 0 := by
  rw [slot_eq_div_mod, Nat.zero_div, Nat.zero_mod]

lemma slot_eq_zero_of_lt {x s : Nat} (hx : x < 2 ^ (s * SW)) : slot x s = 0 := by
  rw [slot_eq_div_mod, Nat.div_eq_of_lt hx, Nat.zero_mod]

lemma slot_div_base (x s : Nat) : slot (x / 2 ^ SW) s = slot x (s + 1) := by
  rw [slot_eq_div_mod, slot_eq_div_mod, Nat.div_div_eq_div_mul, ← pow_add]
  congr 2; ring

lemma sum_slot_eq (n x : Nat) (hx : x < 2 ^ (n * SW)) :
    ∑ s ∈ Finset.range n, slot x s * (2 ^ SW) ^ s = x := by
  induction n generalizing x with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_mul, pow_zero] at hx ⊢; omega
  | succ n ih =>
    have hdiv : x / 2 ^ SW < 2 ^ (n * SW) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      have heq : n * SW + SW = (n + 1) * SW := by ring
      rwa [heq]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one]
    have h1 : ∑ k ∈ Finset.range n, slot x (k + 1) * (2 ^ SW) ^ (k + 1) =
        2 ^ SW * ∑ k ∈ Finset.range n, slot (x / 2 ^ SW) k * (2 ^ SW) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [slot_div_base, pow_succ']; ring
    rw [h1, ih (x / 2 ^ SW) hdiv]
    have h0 : slot x 0 = x % 2 ^ SW := by
      simp [slot_eq_div_mod]
    rw [h0]
    exact Nat.div_add_mod x (2 ^ SW)

lemma slot_sum_base_lt (n : Nat) (c : Nat → Nat) (hc : ∀ s < n, c s < 2 ^ SW) :
    (∑ s ∈ Finset.range n, c s * (2 ^ SW) ^ s) < 2 ^ (n * SW) ∧
    ∀ s, slot (∑ k ∈ Finset.range n, c k * (2 ^ SW) ^ k) s = if s < n then c s else 0 := by
  induction n generalizing c with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_mul, pow_zero]
    exact ⟨Nat.zero_lt_one, fun s => by simp [slot_zero]⟩
  | succ n ih =>
    have hc0 : c 0 < 2 ^ SW := hc 0 (Nat.zero_lt_succ n)
    have hct : ∀ k < n, c (k + 1) < 2 ^ SW := fun k hk => hc (k + 1) (Nat.succ_lt_succ hk)
    obtain ⟨hlt, hslot⟩ := ih (fun k => c (k + 1)) hct
    set S := ∑ k ∈ Finset.range n, c (k + 1) * (2 ^ SW) ^ k
    have hrew : ∑ k ∈ Finset.range (n + 1), c k * (2 ^ SW) ^ k = c 0 + 2 ^ SW * S := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ']; ring
    rw [hrew]
    constructor
    · have h1 : c 0 + 2 ^ SW * S < 2 ^ SW * (S + 1) := by linarith
      have h2 : 2 ^ SW * (S + 1) ≤ 2 ^ SW * 2 ^ (n * SW) :=
        Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hlt)
      have h3 : 2 ^ SW * 2 ^ (n * SW) = 2 ^ ((n + 1) * SW) := by
        rw [← pow_add]; congr 1; ring
      omega
    · intro s
      cases s with
      | zero =>
        simp only [Nat.zero_lt_succ, ↓reduceIte, slot_eq_div_mod, zero_mul, pow_zero, Nat.div_one]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc0]
      | succ k =>
        rw [← slot_div_base]
        have hdiv : (c 0 + 2 ^ SW * S) / 2 ^ SW = S := by
          rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hc0, zero_add]
        rw [hdiv, hslot k]
        by_cases hk : k < n
        · simp [hk, Nat.succ_lt_succ hk]
        · have hk' : ¬ k + 1 < n + 1 := by omega
          simp [hk, hk']

lemma slot_add_of_lt {a b : Nat} (h : ∀ s, slot a s + slot b s < 2 ^ SW) :
    ∀ s, slot (a + b) s = slot a s + slot b s := by
  intro s
  induction s generalizing a b with
  | zero =>
    have h0 := h 0
    simp only [slot_eq_div_mod, zero_mul, pow_zero, Nat.div_one] at h0 ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
  | succ s ih =>
    have h0 := h 0
    simp only [slot_eq_div_mod, zero_mul, pow_zero, Nat.div_one] at h0
    have hdiv : (a + b) / 2 ^ SW = a / 2 ^ SW + b / 2 ^ SW := by
      have ha := (Nat.div_add_mod a (2 ^ SW)).symm
      have hb := (Nat.div_add_mod b (2 ^ SW)).symm
      have heq : a + b = (a % 2 ^ SW + b % 2 ^ SW) + 2 ^ SW * (a / 2 ^ SW + b / 2 ^ SW) := by
        linarith
      rw [heq, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h0, zero_add]
    rw [← slot_div_base, hdiv, ← slot_div_base a, ← slot_div_base b]
    exact ih fun t => by rw [slot_div_base, slot_div_base]; exact h (t + 1)

lemma add_lt_of_slot_add_lt {n a b : Nat} (ha : a < 2 ^ (n * SW)) (hb : b < 2 ^ (n * SW))
    (h : ∀ s < n, slot a s + slot b s < 2 ^ SW) :
    a + b < 2 ^ (n * SW) ∧ ∀ s, slot (a + b) s = slot a s + slot b s := by
  have hall : ∀ s, slot a s + slot b s < 2 ^ SW := by
    intro s
    by_cases hs : s < n
    · exact h s hs
    · have hle : n * SW ≤ s * SW := Nat.mul_le_mul_right SW (Nat.le_of_not_lt hs)
      have ha0 : slot a s = 0 :=
        slot_eq_zero_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hle))
      have hb0 : slot b s = 0 :=
        slot_eq_zero_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) hle))
      rw [ha0, hb0]; positivity
  have hsum : a + b = ∑ s ∈ Finset.range n, (slot a s + slot b s) * (2 ^ SW) ^ s := by
    conv_lhs => rw [← sum_slot_eq n a ha, ← sum_slot_eq n b hb]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => (add_mul _ _ _).symm
  constructor
  · rw [hsum]; exact (slot_sum_base_lt n (fun s => slot a s + slot b s) h).1
  · exact slot_add_of_lt hall

lemma sub_lt_of_slot_le {n a b : Nat} (ha : a < 2 ^ (n * SW)) (hb : b < 2 ^ (n * SW))
    (h : ∀ s < n, slot b s ≤ slot a s) :
    a - b < 2 ^ (n * SW) ∧ ∀ s, slot (a - b) s = slot a s - slot b s := by
  set c : Nat → Nat := fun s => slot a s - slot b s
  have hc : ∀ s < n, c s < 2 ^ SW := fun s _ => lt_of_le_of_lt (Nat.sub_le _ _) (slot_lt a s)
  obtain ⟨hXlt, hXslot⟩ := slot_sum_base_lt n c hc
  set X := ∑ s ∈ Finset.range n, c s * (2 ^ SW) ^ s
  have hXadd : X + b = a := by
    rw [← sum_slot_eq n b hb, ← sum_slot_eq n a ha]
    dsimp only [X, c]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hle := h s (Finset.mem_range.mp hs)
    rw [← add_mul, Nat.sub_add_cancel hle]
  have hsub : a - b = X := by omega
  rw [hsub]
  refine ⟨hXlt, fun s => ?_⟩
  rw [hXslot s]
  by_cases hs : s < n
  · simp [hs, c]
  · have hle : n * SW ≤ s * SW := Nat.mul_le_mul_right SW (Nat.le_of_not_lt hs)
    have ha0 : slot a s = 0 :=
      slot_eq_zero_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hle))
    have hb0 : slot b s = 0 :=
      slot_eq_zero_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) hle))
    simp [hs, ha0, hb0]

lemma slot_land (a b s : Nat) : slot (a &&& b) s = (slot a s) &&& (slot b s) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and, testBit_slot]
  by_cases hj : j < SW <;> simp [hj]

lemma slot_lor (a b s : Nat) : slot (a ||| b) s = (slot a s) ||| (slot b s) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_or, testBit_slot]
  by_cases hj : j < SW <;> simp [hj]

lemma land_lt_of_left_lt {a b B : Nat} (ha : a < B) : a &&& b < B :=
  lt_of_le_of_lt Nat.and_le_left ha

lemma land_lt_of_right_lt {a b B : Nat} (hb : b < B) : a &&& b < B :=
  lt_of_le_of_lt Nat.and_le_right hb

lemma land_pow_two_sub_one (x k : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]

lemma land_pow_two (x k : Nat) :
    x &&& (2 ^ k) = if x.testBit k then 2 ^ k else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases h : k = j
  · subst h; cases x.testBit k <;> simp
  · cases x.testBit k <;> simp [h]

/-- Exact slot value of `2^(n * SW) - 1`: `2^SW - 1` for `s < n` and `0` for `s ≥ n`. -/
lemma slot_pow_slots_sub_one (n s : Nat) :
    slot (2 ^ (n * SW) - 1) s = if s < n then 2 ^ SW - 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_slot, Nat.testBit_two_pow_sub_one]
  by_cases hs : s < n
  · simp only [hs, ↓reduceIte, Nat.testBit_two_pow_sub_one]
    by_cases hj : j < SW
    · have hlt : s * SW + j < n * SW := by
        have h1 : (s + 1) * SW ≤ n * SW := Nat.mul_le_mul_right SW hs
        linarith
      simp [hj, hlt]
    · simp [hj]
  · simp only [hs, ↓reduceIte, Nat.zero_testBit]
    by_cases hj : j < SW
    · have hge : n * SW ≤ s * SW + j := by
        have h1 : n * SW ≤ s * SW := Nat.mul_le_mul_right SW (Nat.le_of_not_lt hs)
        omega
      have hnot : ¬ s * SW + j < n * SW := by omega
      simp [hj, hnot]
    · simp [hj]

/-- Masking by `2^(n * SW) - 1` truncates to slots `< n`. -/
lemma slot_land_lim (n x s : Nat) :
    slot (x &&& (2 ^ (n * SW) - 1)) s = if s < n then slot x s else 0 := by
  rw [slot_land, slot_pow_slots_sub_one]
  by_cases hs : s < n
  · simp only [hs, ↓reduceIte, land_pow_two_sub_one, Nat.mod_eq_of_lt (slot_lt x s)]
  · simp [hs]

/-- Exact slot-wise shift right by `k` whole slots (`k * SW` bits). -/
lemma slot_shiftRight_slots (x k s : Nat) :
    slot (x >>> (k * SW)) s = slot x (s + k) := by
  rw [Nat.shiftRight_eq_div_pow, slot_eq_div_mod, slot_eq_div_mod, Nat.div_div_eq_div_mul,
    ← pow_add]
  congr 2; ring

/-- Exact slot-wise Kronecker convolution via `Nat.mul` when L1 product `< 2^SW`. -/
lemma slot_mul_of_sum_lt {n m a b : Nat} (ha : a < 2 ^ (n * SW)) (hb : b < 2 ^ (m * SW))
    (hsum : (∑ i ∈ Finset.range n, slot a i) * (∑ j ∈ Finset.range m, slot b j) < 2 ^ SW) :
    a * b < 2 ^ ((n + m) * SW) ∧
    ∀ s, slot (a * b) s = ∑ i ∈ Finset.range (s + 1), slot a i * slot b (s - i) := by
  set c : Nat → Nat := fun s => ∑ i ∈ Finset.range (s + 1), slot a i * slot b (s - i)
  have ha0 : ∀ i, n ≤ i → slot a i = 0 := fun i hi =>
    slot_eq_zero_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_right SW hi)))
  have hb0 : ∀ j, m ≤ j → slot b j = 0 := fun j hj =>
    slot_eq_zero_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_right SW hj)))
  have hc_lt : ∀ s, c s < 2 ^ SW := by
    intro s
    refine lt_of_le_of_lt ?_ hsum
    have hle1 : c s ≤ ∑ i ∈ Finset.range n, slot a i * (∑ j ∈ Finset.range m, slot b j) := by
      have hrew : c s = ∑ i ∈ Finset.range (s + 1),
          if i < n ∧ s - i < m then slot a i * slot b (s - i) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h1 : i < n
        · by_cases h2 : s - i < m
          · simp [h1, h2]
          · simp [h1, h2, hb0 (s - i) (Nat.le_of_not_lt h2)]
        · simp [h1, ha0 i (Nat.le_of_not_lt h1)]
      rw [hrew]
      have hsub : ∑ i ∈ Finset.range (s + 1),
            (if i < n ∧ s - i < m then slot a i * slot b (s - i) else 0)
          ≤ ∑ i ∈ Finset.range n,
            (if i ≤ s ∧ s - i < m then slot a i * slot b (s - i) else 0) := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
        omega
      refine le_trans hsub (Finset.sum_le_sum fun i _ => ?_)
      split_ifs with hcond
      · exact Nat.mul_le_mul_left _
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hcond.2))
      · exact Nat.zero_le _
    rw [← Finset.sum_mul] at hle1
    exact hle1
  have hab : a * b = ∑ s ∈ Finset.range (n + m), c s * (2 ^ SW) ^ s := by
    rw [← sum_slot_eq n a ha, ← sum_slot_eq m b hb, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have h1 : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m,
          slot a i * (2 ^ SW) ^ i * (slot b j * (2 ^ SW) ^ j)
        = ∑ p ∈ Finset.range n ×ˢ Finset.range m,
          (slot a p.1 * slot b p.2) * (2 ^ SW) ^ (p.1 + p.2) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add]; ring
    rw [h1]
    have hfib : ∑ p ∈ Finset.range n ×ˢ Finset.range m,
          (slot a p.1 * slot b p.2) * (2 ^ SW) ^ (p.1 + p.2)
        = ∑ s ∈ Finset.range (n + m),
            ∑ p ∈ (Finset.range n ×ˢ Finset.range m).filter (fun p => p.1 + p.2 = s),
              (slot a p.1 * slot b p.2) * (2 ^ SW) ^ (p.1 + p.2) := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
      simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
      omega
    rw [hfib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h2 : ∑ p ∈ (Finset.range n ×ˢ Finset.range m).filter (fun p => p.1 + p.2 = s),
          (slot a p.1 * slot b p.2) * (2 ^ SW) ^ (p.1 + p.2)
        = (∑ p ∈ (Finset.range n ×ˢ Finset.range m).filter (fun p => p.1 + p.2 = s),
            slot a p.1 * slot b p.2) * (2 ^ SW) ^ s := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [h2]
    congr 1
    dsimp only [c]
    symm
    have hbij : ∑ i ∈ (Finset.range (s + 1)).filter (fun i => i < n ∧ s - i < m),
          slot a i * slot b (s - i)
        = ∑ p ∈ (Finset.range n ×ˢ Finset.range m).filter (fun p => p.1 + p.2 = s),
          slot a p.1 * slot b p.2 := by
      refine Finset.sum_bij (fun i _ => (i, s - i)) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hi ⊢
        omega
      · intro i₁ _ i₂ _ h; exact congrArg Prod.fst h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        refine ⟨p.1, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range]; omega
        · exact Prod.ext rfl (by omega)
      · intro i _; rfl
    rw [← hbij]
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun i => i < n ∧ s - i < m) (Finset.range (s + 1)))]
    intro i hi hni
    simp only [Finset.mem_filter, Finset.mem_range, not_and] at hi hni
    by_cases h1 : i < n
    · have h2 : m ≤ s - i := Nat.le_of_not_lt (hni hi h1)
      simp [hb0 (s - i) h2]
    · simp [ha0 i (Nat.le_of_not_lt h1)]
  obtain ⟨hlt, hslot⟩ := slot_sum_base_lt (n + m) c (fun s _ => hc_lt s)
  rw [hab]
  refine ⟨hlt, fun s => ?_⟩
  rw [hslot s]
  by_cases hs : s < n + m
  · simp [hs, c]
  · simp only [hs, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h1 : i < n
    · have h2 : m ≤ s - i := by omega
      simp [hb0 (s - i) h2]
    · simp [ha0 i (Nat.le_of_not_lt h1)]

/-- Exact slot-wise scalar multiplication when `slot a s * c < 2^SW` for all `s < n`. -/
lemma slot_mul_scalar {n a c : Nat} (ha : a < 2 ^ (n * SW))
    (hc : ∀ s < n, slot a s * c < 2 ^ SW) :
    a * c < 2 ^ (n * SW) ∧ ∀ s, slot (a * c) s = slot a s * c := by
  have hsum : a * c = ∑ s ∈ Finset.range n, (slot a s * c) * (2 ^ SW) ^ s := by
    conv_lhs => rw [← sum_slot_eq n a ha]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => by ring
  obtain ⟨hlt, hslot⟩ := slot_sum_base_lt n (fun s => slot a s * c) hc
  rw [hsum]
  refine ⟨hlt, fun s => ?_⟩
  rw [hslot s]
  by_cases hs : s < n
  · simp [hs]
  · simp only [hs, ↓reduceIte]
    have ha0 : slot a s = 0 :=
      slot_eq_zero_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num)
        (Nat.mul_le_mul_right SW (Nat.le_of_not_lt hs))))
    simp [ha0]

/-- Replicate a `SW`-bit atom across `2^k` consecutive `SW`-bit slots. -/
def repSlots : Nat → Nat → Nat
  | 0, atom => atom
  | k + 1, atom =>
    let sub := repSlots k atom
    Nat.add sub (Nat.shiftLeft sub (Nat.shiftLeft SW k))

lemma repSlots_spec (k atom : Nat) (ha : atom < 2 ^ SW) :
    repSlots k atom < 2 ^ (2 ^ k * SW) ∧
    ∀ s, slot (repSlots k atom) s = if s < 2 ^ k then atom else 0 := by
  induction k with
  | zero =>
    simp only [repSlots, pow_zero, one_mul]
    refine ⟨ha, fun s => ?_⟩
    cases s with
    | zero => simp [slot_eq_div_mod, Nat.mod_eq_of_lt ha]
    | succ s =>
      have hnot : ¬ s + 1 < 1 := by omega
      simp only [hnot, ↓reduceIte]
      exact slot_eq_zero_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num)
        (Nat.le_mul_of_pos_left SW (Nat.succ_pos s))))
  | succ k ih =>
    obtain ⟨hlt, hslot⟩ := ih
    set sub := repSlots k atom
    have hval : repSlots (k + 1) atom = sub + sub * 2 ^ (2 ^ k * SW) := by
      simp only [repSlots, nat_add_eq, nat_shl_eq, sub]
      rw [mul_comm SW (2 ^ k)]
    have hlt' : repSlots (k + 1) atom < 2 ^ (2 ^ (k + 1) * SW) := by
      rw [hval]
      have hpow : 2 ^ (2 ^ (k + 1) * SW) = 2 ^ (2 ^ k * SW) * 2 ^ (2 ^ k * SW) := by
        rw [← pow_add, ← two_mul, ← mul_assoc, ← pow_succ']
      rw [hpow]
      have hstep : sub + sub * 2 ^ (2 ^ k * SW) < (sub + 1) * 2 ^ (2 ^ k * SW) := by
        rw [add_mul, one_mul, add_comm (sub * _)]
        exact Nat.add_lt_add_right hlt _
      exact lt_of_lt_of_le hstep (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt))
    refine ⟨hlt', fun s => ?_⟩
    rw [hval]
    by_cases h1 : s < 2 ^ k
    · have h1' : s < 2 ^ (k + 1) :=
        lt_trans h1 (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k))
      simp only [h1', ↓reduceIte]
      rw [slot_eq_div_mod]
      have hdiv : (sub + sub * 2 ^ (2 ^ k * SW)) / 2 ^ (s * SW) =
          sub / 2 ^ (s * SW) + sub * 2 ^ ((2 ^ k - s) * SW) := by
        have hfac : sub * 2 ^ (2 ^ k * SW) = (sub * 2 ^ ((2 ^ k - s) * SW)) * 2 ^ (s * SW) := by
          rw [mul_assoc, ← pow_add, ← add_mul, Nat.sub_add_cancel (Nat.le_of_lt h1)]
        rw [hfac, Nat.add_mul_div_right _ _ (by positivity)]
      rw [hdiv]
      have hmod : (sub * 2 ^ ((2 ^ k - s) * SW)) % 2 ^ SW = 0 := by
        have hge : 1 ≤ 2 ^ k - s := by omega
        have hdvd : 2 ^ SW ∣ 2 ^ ((2 ^ k - s) * SW) :=
          Nat.pow_dvd_pow 2 (Nat.le_mul_of_pos_left SW hge)
        exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd _)
      rw [Nat.add_mod, hmod, add_zero, Nat.mod_mod, ← slot_eq_div_mod, hslot s]
      simp [h1]
    · by_cases h2 : s < 2 ^ (k + 1)
      · simp only [h2, ↓reduceIte]
        rw [slot_eq_div_mod]
        have hle : 2 ^ k ≤ s := Nat.le_of_not_lt h1
        have hdiv : (sub + sub * 2 ^ (2 ^ k * SW)) / 2 ^ (s * SW) =
            sub / 2 ^ ((s - 2 ^ k) * SW) := by
          have hsp : 2 ^ (s * SW) = 2 ^ (2 ^ k * SW) * 2 ^ ((s - 2 ^ k) * SW) := by
            rw [← pow_add, ← add_mul, Nat.add_sub_of_le hle]
          rw [hsp, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
            Nat.div_eq_of_lt hlt, zero_add]
        rw [hdiv, ← slot_eq_div_mod, hslot (s - 2 ^ k)]
        have hsub_lt : s - 2 ^ k < 2 ^ k := by rw [pow_succ] at h2; omega
        simp [hsub_lt]
      · simp only [h2, ↓reduceIte]
        have hle : 2 ^ (k + 1) * SW ≤ s * SW := Nat.mul_le_mul_right SW (Nat.le_of_not_lt h2)
        exact slot_eq_zero_of_lt (lt_of_lt_of_le (by rw [← hval]; exact hlt')
          (Nat.pow_le_pow_right (by norm_num) hle))

/-- Replicate a `SW`-bit atom across exactly `n ≤ 2^k` slots. -/
def repSlotsN (k n atom : Nat) : Nat :=
  Nat.land (repSlots k atom) (Nat.sub (Nat.shiftLeft 1 (Nat.mul n SW)) 1)

lemma repSlotsN_spec {k n atom : Nat} (hn : n ≤ 2 ^ k) (ha : atom < 2 ^ SW) :
    repSlotsN k n atom < 2 ^ (n * SW) ∧
    ∀ s, slot (repSlotsN k n atom) s = if s < n then atom else 0 := by
  have h1 : Nat.sub (Nat.shiftLeft 1 (Nat.mul n SW)) 1 = 2 ^ (n * SW) - 1 := by
    rw [nat_sub_eq, nat_shl_eq, nat_mul_eq, one_mul]
  have hrep := repSlots_spec k atom ha
  refine ⟨?_, fun s => ?_⟩
  · rw [repSlotsN, nat_land_eq, h1]
    exact land_lt_of_right_lt (Nat.sub_lt (by positivity) Nat.zero_lt_one)
  · rw [repSlotsN, nat_land_eq, h1, slot_land_lim, hrep.2 s]
    by_cases hs : s < n
    · have hs2 : s < 2 ^ k := lt_of_lt_of_le hs hn
      simp [hs, hs2]
    · simp [hs]

/-- Build a full-slot bitmask setting all `SW` bits in every slot `s ∈ L`. -/
def maskOfSlots : List Nat → Nat
  | [] => 0
  | s :: rest => Nat.lor (Nat.shiftLeft ALL_SLOT (Nat.mul s SW)) (maskOfSlots rest)

lemma slot_allSlot_shl (s t : Nat) :
    slot (ALL_SLOT * 2 ^ (s * SW)) t = if t = s then 2 ^ SW - 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_slot, ALL_SLOT_eq, Nat.testBit_mul_two_pow]
  by_cases ht : t = s
  · subst ht
    simp only [↓reduceIte, Nat.testBit_two_pow_sub_one]
    by_cases hj : j < SW
    · simp [hj]
    · simp [hj]
  · simp only [ht, ↓reduceIte, Nat.zero_testBit]
    by_cases hj : j < SW
    · by_cases hge : s * SW ≤ t * SW + j
      · have hgt : ¬ t * SW + j - s * SW < SW := by
          have hlt : s < t ∨ t < s := Nat.lt_or_gt_of_ne (Ne.symm ht)
          rcases hlt with hst | hts
          · have h1 : (s + 1) * SW ≤ t * SW := Nat.mul_le_mul_right SW hst
            have h2 : (s + 1) * SW = s * SW + SW := by ring
            omega
          · have h1 : (t + 1) * SW ≤ s * SW := Nat.mul_le_mul_right SW hts
            have h2 : (t + 1) * SW = t * SW + SW := by ring
            omega
        simp [hj, hge, hgt]
      · simp [hj, hge]
    · simp [hj]

lemma maskOfSlots_spec (L : List Nat) (n : Nat) (hL : ∀ s ∈ L, s < n) :
    maskOfSlots L < 2 ^ (n * SW) ∧
    ∀ t, slot (maskOfSlots L) t = if t ∈ L then 2 ^ SW - 1 else 0 := by
  induction L with
  | nil =>
    exact ⟨by positivity, fun t => by simp [maskOfSlots, slot_zero]⟩
  | cons s rest ih =>
    have hs : s < n := hL s (List.mem_cons_self ..)
    obtain ⟨hlt, hslot⟩ := ih (fun u hu => hL u (List.mem_cons_of_mem s hu))
    have hshift_lt : ALL_SLOT * 2 ^ (s * SW) < 2 ^ (n * SW) := by
      rw [ALL_SLOT_eq]
      have h1 : (2 ^ SW - 1) * 2 ^ (s * SW) < 2 ^ SW * 2 ^ (s * SW) :=
        Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by positivity) Nat.zero_lt_one) (by positivity)
      have h2 : 2 ^ SW * 2 ^ (s * SW) = 2 ^ ((s + 1) * SW) := by
        rw [← pow_add]; congr 1; ring
      have h3 : 2 ^ ((s + 1) * SW) ≤ 2 ^ (n * SW) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right SW hs)
      omega
    have hlor_lt : (ALL_SLOT * 2 ^ (s * SW)) ||| maskOfSlots rest < 2 ^ (n * SW) :=
      Nat.or_lt_two_pow hshift_lt hlt
    refine ⟨by simpa only [maskOfSlots, nat_lor_eq, nat_shl_eq, nat_mul_eq] using hlor_lt,
      fun t => ?_⟩
    rw [maskOfSlots, nat_lor_eq, nat_shl_eq, nat_mul_eq, slot_lor, slot_allSlot_shl, hslot t]
    by_cases hts : t = s
    · subst hts
      simp only [↓reduceIte, List.mem_cons, true_or]
      by_cases hm : t ∈ rest
      · simp [hm]
      · simp [hm]
    · simp only [hts, ↓reduceIte, Nat.zero_or, List.mem_cons, false_or]

/-- Parametric slot-wise right shift by `sh` bits (`sh < SW`) using mask `keepMask` whose
first `n` slots equal `2^(SW - sh) - 1`. -/
@[inline] def shiftSlotsByWith (keepMask x sh : Nat) : Nat :=
  Nat.land (Nat.shiftRight x sh) keepMask

lemma shiftSlotsByWith_spec {n sh keepMask x : Nat}
    (hsh : sh < SW)
    (hx : x < 2 ^ (n * SW))
    (hmk_lt : keepMask < 2 ^ (n * SW))
    (hmk : ∀ s, slot keepMask s = if s < n then 2 ^ (SW - sh) - 1 else 0) :
    shiftSlotsByWith keepMask x sh < 2 ^ (n * SW) ∧
    ∀ s, slot (shiftSlotsByWith keepMask x sh) s = slot x s / 2 ^ sh := by
  have hlt : shiftSlotsByWith keepMask x sh < 2 ^ (n * SW) := by
    rw [shiftSlotsByWith, nat_land_eq]
    exact land_lt_of_right_lt hmk_lt
  refine ⟨hlt, fun s => ?_⟩
  apply Nat.eq_of_testBit_eq
  intro j
  rw [shiftSlotsByWith, nat_land_eq, nat_shr_eq, slot_land, Nat.testBit_and, hmk s,
    testBit_slot, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, testBit_slot]
  by_cases hs : s < n
  · simp only [hs, ↓reduceIte, Nat.testBit_two_pow_sub_one]
    by_cases hj : j < SW - sh
    · have hjW : j < SW := by omega
      have hjb : sh + j < SW := by omega
      have hadd : s * SW + j + sh = s * SW + (sh + j) := by omega
      have hadd2 : j + sh = sh + j := by omega
      simp [hj, hjW, hjb, hadd, hadd2]
    · have hjb : ¬ j + sh < SW := by omega
      simp [hj, hjb]
  · simp only [hs, ↓reduceIte, Nat.zero_testBit, Bool.and_false]
    have hle : n * SW ≤ s * SW := Nat.mul_le_mul_right SW (Nat.le_of_not_lt hs)
    have htb : x.testBit (s * SW + (j + sh)) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [htb]

/-- Branchless SWAR slot-wise cancellation of `(p, n)` across `nSlots` slots using precomputed
`topMask` (bit `SW1` set) and `loMask` (lower `SW1` bits set). -/
@[inline] def cancelOnlyWith (topMask loMask p n : Nat) : Nat × Nat :=
  let diff_pn := Nat.sub (Nat.add topMask p) n
  let geBit := Nat.land diff_pn topMask
  let geMask := Nat.sub geBit (Nat.shiftRight geBit SW1)
  let p_clean := Nat.land diff_pn geMask
  let diff_np := Nat.sub (Nat.add topMask n) p
  let ltMask := Nat.sub loMask geMask
  let n_clean := Nat.land diff_np ltMask
  (p_clean, n_clean)

lemma cancelOnlyWith_spec {nSlots topMask loMask p n : Nat}
    (htop_lt : topMask < 2 ^ (nSlots * SW))
    (htop : ∀ s, slot topMask s = if s < nSlots then 2 ^ SW1 else 0)
    (hlo_lt : loMask < 2 ^ (nSlots * SW))
    (hlo : ∀ s, slot loMask s = if s < nSlots then 2 ^ SW1 - 1 else 0)
    (hp : p < 2 ^ (nSlots * SW)) (hn : n < 2 ^ (nSlots * SW))
    (hp_lt : ∀ s < nSlots, slot p s < 2 ^ SW1)
    (hn_lt : ∀ s < nSlots, slot n s < 2 ^ SW1) :
    (cancelOnlyWith topMask loMask p n).1 < 2 ^ (nSlots * SW) ∧
    (cancelOnlyWith topMask loMask p n).2 < 2 ^ (nSlots * SW) ∧
    (∀ s, slot (cancelOnlyWith topMask loMask p n).1 s = slot p s - slot n s) ∧
    (∀ s, slot (cancelOnlyWith topMask loMask p n).2 s = slot n s - slot p s) := by
  have hp0 : ∀ s, nSlots ≤ s → slot p s = 0 := fun s hs =>
    slot_eq_zero_of_lt (lt_of_lt_of_le hp (Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_right SW hs)))
  have hn0 : ∀ s, nSlots ≤ s → slot n s = 0 := fun s hs =>
    slot_eq_zero_of_lt (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_right SW hs)))
  have hW : 2 ^ SW = 2 ^ SW1 + 2 ^ SW1 := by unfold SW SW1; ring
  have htp := add_lt_of_slot_add_lt htop_lt hp (fun s hs => by
    rw [htop s]; simp only [hs, ↓reduceIte]; have := hp_lt s hs; omega)
  have htn := add_lt_of_slot_add_lt htop_lt hn (fun s hs => by
    rw [htop s]; simp only [hs, ↓reduceIte]; have := hn_lt s hs; omega)
  set diff_pn := topMask + p - n
  set diff_np := topMask + n - p
  have hdpn := sub_lt_of_slot_le htp.1 hn (fun s hs => by
    rw [htp.2 s, htop s]; simp only [hs, ↓reduceIte]; have := hn_lt s hs; omega)
  have hdnp := sub_lt_of_slot_le htn.1 hp (fun s hs => by
    rw [htn.2 s, htop s]; simp only [hs, ↓reduceIte]; have := hp_lt s hs; omega)
  set geBit := diff_pn &&& topMask
  have hgeBit_lt : geBit < 2 ^ (nSlots * SW) := land_lt_of_left_lt hdpn.1
  have hgeBit_slot : ∀ s,
      slot geBit s = if s < nSlots ∧ slot n s ≤ slot p s then 2 ^ SW1 else 0 := by
    intro s
    rw [slot_land, hdpn.2 s, htp.2 s, htop s]
    by_cases hs : s < nSlots
    · simp only [hs, ↓reduceIte, true_and]
      rw [land_pow_two]
      have hp' := hp_lt s hs; have hn' := hn_lt s hs
      have htb : (2 ^ SW1 + slot p s - slot n s).testBit SW1 = decide (slot n s ≤ slot p s) := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        by_cases hle : slot n s ≤ slot p s
        · have hdiv : (2 ^ SW1 + slot p s - slot n s) / 2 ^ SW1 = 1 :=
            Nat.div_eq_of_lt_le (by omega) (by omega)
          simp [hle, hdiv]
        · have hdiv : (2 ^ SW1 + slot p s - slot n s) / 2 ^ SW1 = 0 :=
            Nat.div_eq_of_lt (by omega)
          simp [hle, hdiv]
      rw [htb]
      by_cases hle : slot n s ≤ slot p s <;> simp [hle]
    · simp [hs]
  set geShift := geBit / 2 ^ SW1
  have hgeShift_lt : geShift < 2 ^ (nSlots * SW) :=
    lt_of_le_of_lt (Nat.div_le_self _ _) hgeBit_lt
  have hgeShift_slot : ∀ s,
      slot geShift s = if s < nSlots ∧ slot n s ≤ slot p s then 1 else 0 := by
    intro s
    apply Nat.eq_of_testBit_eq
    intro j
    rw [testBit_slot, Nat.testBit_div_two_pow]
    by_cases hj0 : j = 0
    · subst hj0
      have h0W : 0 < SW := by decide
      have hW1W : SW1 < SW := by decide
      have htb := testBit_slot geBit s SW1
      simp only [hW1W, decide_true, Bool.true_and] at htb
      simp only [h0W, decide_true, Bool.true_and, add_zero]
      rw [← htb, hgeBit_slot s]
      split_ifs <;> simp
    · have h1 : (if s < nSlots ∧ slot n s ≤ slot p s then (1 : Nat) else 0).testBit j = false := by
        split_ifs
        · rw [Bool.eq_false_iff]; intro ht
          exact hj0 (Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht)
        · simp
      rw [h1]
      by_cases hjW : j < SW
      · simp only [hjW, decide_true, Bool.true_and]
        have hpos : s * SW + j + SW1 = (s + 1) * SW + (j - 1) := by unfold SW SW1 at *; omega
        rw [hpos]
        have hltW : j - 1 < SW := by omega
        have htb := testBit_slot geBit (s + 1) (j - 1)
        simp only [hltW, decide_true, Bool.true_and] at htb
        rw [← htb, hgeBit_slot (s + 1)]
        have hne : SW1 ≠ j - 1 := by unfold SW SW1 at *; omega
        split_ifs <;> simp [hne]
      · simp [hjW]
  set geMask := geBit - geShift
  have hgeMask := sub_lt_of_slot_le hgeBit_lt hgeShift_lt (fun s _ => by
    rw [hgeBit_slot s, hgeShift_slot s]
    split_ifs <;> [exact Nat.one_le_two_pow; exact le_refl 0])
  have hgeMask_slot : ∀ s,
      slot geMask s = if s < nSlots ∧ slot n s ≤ slot p s then 2 ^ SW1 - 1 else 0 := by
    intro s
    rw [hgeMask.2 s, hgeBit_slot s, hgeShift_slot s]
    split_ifs <;> rfl
  set ltMask := loMask - geMask
  have hltMask := sub_lt_of_slot_le hlo_lt hgeMask.1 (fun s hs => by
    rw [hlo s, hgeMask_slot s]
    simp only [hs, ↓reduceIte, true_and]
    split_ifs <;> omega)
  have hltMask_slot : ∀ s,
      slot ltMask s = if s < nSlots ∧ ¬ slot n s ≤ slot p s then 2 ^ SW1 - 1 else 0 := by
    intro s
    rw [hltMask.2 s, hlo s, hgeMask_slot s]
    by_cases hs : s < nSlots
    · by_cases hle : slot n s ≤ slot p s <;> simp [hs, hle]
    · simp [hs]
  have h_eq1 : (cancelOnlyWith topMask loMask p n).1 = diff_pn &&& geMask := by
    simp only [cancelOnlyWith, nat_add_eq, nat_sub_eq, nat_land_eq, nat_shr_eq,
      diff_pn, geBit, geShift, geMask]
  have h_eq2 : (cancelOnlyWith topMask loMask p n).2 = diff_np &&& ltMask := by
    simp only [cancelOnlyWith, nat_add_eq, nat_sub_eq, nat_land_eq, nat_shr_eq,
      diff_pn, diff_np, geBit, geShift, geMask, ltMask]
  rw [h_eq1, h_eq2]
  refine ⟨land_lt_of_left_lt hdpn.1, land_lt_of_left_lt hdnp.1, ?_, ?_⟩
  · intro s
    rw [slot_land, hdpn.2 s, htp.2 s, htop s, hgeMask_slot s]
    by_cases hs : s < nSlots
    · by_cases hle : slot n s ≤ slot p s
      · simp only [hs, hle, and_self, ↓reduceIte]
        rw [land_pow_two_sub_one]
        have hp' := hp_lt s hs
        have hrew : 2 ^ SW1 + slot p s - slot n s = (slot p s - slot n s) + 2 ^ SW1 := by omega
        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · simp only [hs, hle, and_false, ↓reduceIte, Nat.and_zero]; omega
    · simp only [hs, false_and, ↓reduceIte, Nat.and_zero]
      rw [hp0 s (Nat.le_of_not_lt hs), hn0 s (Nat.le_of_not_lt hs)]
  · intro s
    rw [slot_land, hdnp.2 s, htn.2 s, htop s, hltMask_slot s]
    by_cases hs : s < nSlots
    · by_cases hle : slot n s ≤ slot p s
      · simp only [hs, hle, not_true_eq_false, and_false, ↓reduceIte, Nat.and_zero]; omega
      · simp only [hs, hle, not_false_eq_true, and_self, ↓reduceIte]
        rw [land_pow_two_sub_one]
        have hn' := hn_lt s hs
        have hrew : 2 ^ SW1 + slot n s - slot p s = (slot n s - slot p s) + 2 ^ SW1 := by omega
        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · simp only [hs, false_and, ↓reduceIte, Nat.and_zero]
      rw [hp0 s (Nat.le_of_not_lt hs), hn0 s (Nat.le_of_not_lt hs)]

/-- Masked 3-multiplication Karatsuba signed convolution over `nSlots` slots. -/
lemma karatsuba_masked_spec {nSlots ap an bp bn : Nat}
    (hap : ap < 2 ^ (nSlots * SW)) (han : an < 2 ^ (nSlots * SW))
    (hbp : bp < 2 ^ (nSlots * SW)) (hbn : bn < 2 ^ (nSlots * SW))
    (hL1a : (∑ i ∈ Finset.range nSlots, slot ap i) +
            (∑ i ∈ Finset.range nSlots, slot an i) ≤ L1_CAP)
    (hL1b : (∑ j ∈ Finset.range nSlots, slot bp j) +
            (∑ j ∈ Finset.range nSlots, slot bn j) ≤ L1_CAP) :
    let lim := 2 ^ (nSlots * SW) - 1
    let pp := (ap * bp) &&& lim
    let nn := (an * bn) &&& lim
    let cross := ((ap + an) * (bp + bn)) &&& lim
    let pRaw := pp + nn
    let nRaw := cross - pRaw
    pRaw < 2 ^ (nSlots * SW) ∧ nRaw < 2 ^ (nSlots * SW) ∧
    (∀ s < nSlots, slot pRaw s < 2 ^ SW1) ∧
    (∀ s < nSlots, slot nRaw s < 2 ^ SW1) ∧
    (∀ s < nSlots, slot pRaw s =
      ∑ i ∈ Finset.range (s + 1), (slot ap i * slot bp (s - i) + slot an i * slot bn (s - i))) ∧
    (∀ s < nSlots, slot nRaw s =
      ∑ i ∈ Finset.range (s + 1), (slot ap i * slot bn (s - i) + slot an i * slot bp (s - i))) := by
  intro lim pp nn cross pRaw nRaw
  have hCapSq : L1_CAP * L1_CAP < 2 ^ SW1 := by norm_num [L1_CAP, SW1]
  have hSW1_lt : 2 ^ SW1 < 2 ^ SW := Nat.pow_lt_pow_right Nat.one_lt_two (by decide)
  have hCapLt : L1_CAP < 2 ^ SW := lt_trans (by norm_num [L1_CAP, SW1]) hSW1_lt
  have hSap_le : ∑ i ∈ Finset.range nSlots, slot ap i ≤ L1_CAP := by omega
  have hSan_le : ∑ i ∈ Finset.range nSlots, slot an i ≤ L1_CAP := by omega
  have hSbp_le : ∑ j ∈ Finset.range nSlots, slot bp j ≤ L1_CAP := by omega
  have hSbn_le : ∑ j ∈ Finset.range nSlots, slot bn j ≤ L1_CAP := by omega
  have ha_add := add_lt_of_slot_add_lt hap han (fun s hs => by
    have h1 := Finset.single_le_sum (f := fun i => slot ap i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hs)
    have h2 := Finset.single_le_sum (f := fun i => slot an i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hs)
    omega)
  have hb_add := add_lt_of_slot_add_lt hbp hbn (fun s hs => by
    have h1 := Finset.single_le_sum (f := fun j => slot bp j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hs)
    have h2 := Finset.single_le_sum (f := fun j => slot bn j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hs)
    omega)
  have hSa_sum : ∑ i ∈ Finset.range nSlots, slot (ap + an) i ≤ L1_CAP := by
    calc ∑ i ∈ Finset.range nSlots, slot (ap + an) i
        = ∑ i ∈ Finset.range nSlots, (slot ap i + slot an i) :=
          Finset.sum_congr rfl fun i _ => ha_add.2 i
      _ = (∑ i ∈ Finset.range nSlots, slot ap i) + (∑ i ∈ Finset.range nSlots, slot an i) :=
          Finset.sum_add_distrib
      _ ≤ L1_CAP := hL1a
  have hSb_sum : ∑ j ∈ Finset.range nSlots, slot (bp + bn) j ≤ L1_CAP := by
    calc ∑ j ∈ Finset.range nSlots, slot (bp + bn) j
        = ∑ j ∈ Finset.range nSlots, (slot bp j + slot bn j) :=
          Finset.sum_congr rfl fun j _ => hb_add.2 j
      _ = (∑ j ∈ Finset.range nSlots, slot bp j) + (∑ j ∈ Finset.range nSlots, slot bn j) :=
          Finset.sum_add_distrib
      _ ≤ L1_CAP := hL1b
  have hpp_mul := slot_mul_of_sum_lt hap hbp
    (lt_of_le_of_lt (Nat.mul_le_mul hSap_le hSbp_le) (lt_trans hCapSq hSW1_lt))
  have hnn_mul := slot_mul_of_sum_lt han hbn
    (lt_of_le_of_lt (Nat.mul_le_mul hSan_le hSbn_le) (lt_trans hCapSq hSW1_lt))
  have hcr_mul := slot_mul_of_sum_lt ha_add.1 hb_add.1
    (lt_of_le_of_lt (Nat.mul_le_mul hSa_sum hSb_sum) (lt_trans hCapSq hSW1_lt))
  have hpp_lt : pp < 2 ^ (nSlots * SW) :=
    land_lt_of_right_lt (Nat.sub_lt (by positivity) Nat.zero_lt_one)
  have hnn_lt : nn < 2 ^ (nSlots * SW) :=
    land_lt_of_right_lt (Nat.sub_lt (by positivity) Nat.zero_lt_one)
  have hcr_lt : cross < 2 ^ (nSlots * SW) :=
    land_lt_of_right_lt (Nat.sub_lt (by positivity) Nat.zero_lt_one)
  have hcr_bound : ∀ s < nSlots, slot cross s < 2 ^ SW1 := by
    intro s hs
    rw [show slot cross s = slot ((ap + an) * (bp + bn)) s by
      simp only [cross, lim, slot_land_lim, hs, ↓reduceIte]]
    rw [hcr_mul.2 s]
    refine lt_of_le_of_lt ?_ hCapSq
    have hle1 : ∑ i ∈ Finset.range (s + 1), slot (ap + an) i * slot (bp + bn) (s - i) ≤
        (∑ i ∈ Finset.range nSlots, slot (ap + an) i) *
        (∑ j ∈ Finset.range nSlots, slot (bp + bn) j) := by
      rw [Finset.sum_mul]
      have hsub : ∑ i ∈ Finset.range (s + 1), slot (ap + an) i * slot (bp + bn) (s - i) ≤
          ∑ i ∈ Finset.range nSlots,
            if i ≤ s then slot (ap + an) i * slot (bp + bn) (s - i) else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
      refine le_trans hsub (Finset.sum_le_sum fun i _ => ?_)
      split_ifs with hle
      · exact Nat.mul_le_mul_left _
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega)))
      · exact Nat.zero_le _
    exact hle1.trans (Nat.mul_le_mul hSa_sum hSb_sum)
  have hcr_split : ∀ s < nSlots,
      slot cross s =
        (slot pp s + slot nn s) +
        ∑ i ∈ Finset.range (s + 1),
          (slot ap i * slot bn (s - i) + slot an i * slot bp (s - i)) := by
    intro s hs
    have h1 : slot pp s = ∑ i ∈ Finset.range (s + 1), slot ap i * slot bp (s - i) := by
      simp only [pp, lim, slot_land_lim, hs, ↓reduceIte]; exact hpp_mul.2 s
    have h2 : slot nn s = ∑ i ∈ Finset.range (s + 1), slot an i * slot bn (s - i) := by
      simp only [nn, lim, slot_land_lim, hs, ↓reduceIte]; exact hnn_mul.2 s
    have h3 : slot cross s =
        ∑ i ∈ Finset.range (s + 1), slot (ap + an) i * slot (bp + bn) (s - i) := by
      simp only [cross, lim, slot_land_lim, hs, ↓reduceIte]; exact hcr_mul.2 s
    rw [h3, h1, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ha_add.2 i, hb_add.2 (s - i)]; ring
  have hpRaw := add_lt_of_slot_add_lt hpp_lt hnn_lt (fun s hs => by
    have hc := hcr_bound s hs; have hsp := hcr_split s hs; omega)
  have hnRaw := sub_lt_of_slot_le hcr_lt hpRaw.1 (fun s hs => by
    rw [hpRaw.2 s]; have hsp := hcr_split s hs; omega)
  refine ⟨hpRaw.1, hnRaw.1, ?_, ?_, ?_, ?_⟩
  · intro s hs; rw [hpRaw.2 s]; have hc := hcr_bound s hs; have hsp := hcr_split s hs; omega
  · intro s hs; rw [hnRaw.2 s, hpRaw.2 s]; have hc := hcr_bound s hs; have hsp := hcr_split s hs
    omega
  · intro s hs
    rw [hpRaw.2 s]
    have h1 : slot pp s = ∑ i ∈ Finset.range (s + 1), slot ap i * slot bp (s - i) := by
      simp only [pp, lim, slot_land_lim, hs, ↓reduceIte]; exact hpp_mul.2 s
    have h2 : slot nn s = ∑ i ∈ Finset.range (s + 1), slot an i * slot bn (s - i) := by
      simp only [nn, lim, slot_land_lim, hs, ↓reduceIte]; exact hnn_mul.2 s
    rw [h1, h2, ← Finset.sum_add_distrib]
  · intro s hs
    rw [hnRaw.2 s, hpRaw.2 s, hcr_split s hs]
    exact Nat.add_sub_cancel_left _ _

/-- O(1) horizontal block sum via multiplication by `onesDeg` (`stride` slots of `1`):
slot `(d + 1) * stride - 1` of `x * onesDeg` equals `∑_{s ∈ [d*stride, (d+1)*stride)} slot x s`. -/
lemma slot_mul_onesDeg {nSlots stride onesDeg x : Nat}
    (hstr : 0 < stride)
    (hx : x < 2 ^ (nSlots * SW))
    (hones_lt : onesDeg < 2 ^ (stride * SW))
    (hones : ∀ j, slot onesDeg j = if j < stride then 1 else 0)
    (hL1 : (∑ i ∈ Finset.range nSlots, slot x i) * stride < 2 ^ SW)
    (d : Nat) :
    slot (x * onesDeg) ((d + 1) * stride - 1) =
      ∑ u ∈ Finset.range stride, slot x (d * stride + u) := by
  have hones_sum : ∑ j ∈ Finset.range stride, slot onesDeg j = stride := by
    have h1 : ∑ j ∈ Finset.range stride, slot onesDeg j = ∑ _j ∈ Finset.range stride, 1 :=
      Finset.sum_congr rfl fun j hj => by rw [hones j]; simp [Finset.mem_range.mp hj]
    rw [h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hmul := slot_mul_of_sum_lt hx hones_lt (by rw [hones_sum]; exact hL1)
  have hds : (d + 1) * stride = d * stride + stride := by ring
  set t := (d + 1) * stride - 1
  have ht_eq : t + 1 = d * stride + stride := by dsimp only [t]; omega
  rw [hmul.2 t]
  have hrew : ∑ i ∈ Finset.range (t + 1), slot x i * slot onesDeg (t - i) =
      ∑ i ∈ (Finset.range (t + 1)).filter (fun i => d * stride ≤ i), slot x i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hit : i ≤ t := by have := Finset.mem_range.mp hi; omega
    rw [hones (t - i)]
    by_cases hge : d * stride ≤ i
    · have hlt : t - i < stride := by omega
      simp [hge, hlt]
    · have hnot : ¬ t - i < stride := by omega
      simp [hge, hnot]
  rw [hrew]
  symm
  refine Finset.sum_bij (fun u _ => d * stride + u) ?_ ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
    omega
  · intro u1 _ u2 _ h; omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    refine ⟨i - d * stride, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _; rfl

/-! ### 3. Degree-Guarded Mixed-Radix Layout (`K = 2, 3, 4`) and Precomputed `SwarCfg` -/

/-- Mixed-radix digit base `B = K + 1` for degree-`K` 5-variable Taylor models. -/
@[inline] def mBase (K : Nat) : Nat := K + 1

/-- Degree-block stride `K * (K + 1)^3 + 1` (strictly greater than every valid remainder). -/
@[inline] def mStride (K : Nat) : Nat := K * (K + 1) ^ 3 + 1

/-- Total number of `SW`-bit slots `(K + 1) * mStride K` (`165`, `772`, `2505`). -/
@[inline] def mNSlots (K : Nat) : Nat := (K + 1) * mStride K

/-- Total degree of slot `s`. -/
@[inline] def slotDeg (K s : Nat) : Nat := s / mStride K

/-- Exponent of variable `0` encoded in slot `s`. -/
@[inline] def slotE0 (K s : Nat) : Nat := (s % mStride K) / (K + 1) ^ 3

/-- Exponent of variable `1` encoded in slot `s`. -/
@[inline] def slotE1 (K s : Nat) : Nat := ((s % mStride K) / (K + 1) ^ 2) % (K + 1)

/-- Exponent of variable `2` encoded in slot `s`. -/
@[inline] def slotE2 (K s : Nat) : Nat := ((s % mStride K) / (K + 1)) % (K + 1)

/-- Exponent of variable `3` encoded in slot `s`. -/
@[inline] def slotE3 (K s : Nat) : Nat := (s % mStride K) % (K + 1)

/-- Exponent of variable `i : Fin 5` encoded in slot `s`. -/
@[inline] def slotExp (K s : Nat) (i : Fin 5) : Nat :=
  match i with
  | ⟨0, _⟩ => slotE0 K s
  | ⟨1, _⟩ => slotE1 K s
  | ⟨2, _⟩ => slotE2 K s
  | ⟨3, _⟩ => slotE3 K s
  | ⟨4, _⟩ => slotDeg K s - (slotE0 K s + slotE1 K s + slotE2 K s + slotE3 K s)

/-- Predicate identifying the valid degree-`≤ K` 5-variable monomial slots. -/
@[inline] def isValidSlot (K s : Nat) : Bool :=
  let d := slotDeg K s
  d.ble K && (slotE0 K s + slotE1 K s + slotE2 K s + slotE3 K s).ble d

/-- Constant slot offset `Δ_ax` corresponding to incrementing exponent `ax` (and total degree)
by `1`. Also equals the exact linear variable slot for variable `ax`. -/
@[inline] def mDelta (K : Nat) (ax : Fin 5) : Nat :=
  match ax with
  | ⟨0, _⟩ => mStride K + (K + 1) ^ 3
  | ⟨1, _⟩ => mStride K + (K + 1) ^ 2
  | ⟨2, _⟩ => mStride K + (K + 1)
  | ⟨3, _⟩ => mStride K + 1
  | ⟨4, _⟩ => mStride K

/-- Exact slot index of the diagonal quadratic monomial `z_i^2` (`i : Fin 5`). -/
@[inline] def mDiag (K : Nat) (i : Fin 5) : Nat :=
  2 * mDelta K i

/-- Monomial value `∏_i (z i)^(slotExp K s i)` associated with slot `s`. -/
noncomputable def monVal (K s : Nat) (z : Fin 5 → ℝ) : ℝ :=
  z 0 ^ slotExp K s 0 * z 1 ^ slotExp K s 1 * z 2 ^ slotExp K s 2 *
    z 3 ^ slotExp K s 3 * z 4 ^ slotExp K s 4

/-- Exact slot index encoding exponents `(e0, e1, e2, e3, e4)`. -/
@[inline] def slotOfExps (K e0 e1 e2 e3 e4 : Nat) : Nat :=
  (e0 + e1 + e2 + e3 + e4) * mStride K +
    e0 * (K + 1) ^ 3 + e1 * (K + 1) ^ 2 + e2 * (K + 1) + e3

lemma mStride_pos (K : Nat) : 0 < mStride K := by
  unfold mStride; omega

lemma mBase_pos (K : Nat) : 0 < K + 1 := Nat.succ_pos K

lemma isValidSlot_iff (K s : Nat) :
    isValidSlot K s = true ↔
      slotDeg K s ≤ K ∧ slotE0 K s + slotE1 K s + slotE2 K s + slotE3 K s ≤ slotDeg K s := by
  simp only [isValidSlot, Bool.and_eq_true, Nat.ble_eq]

lemma valid_slot_lt_nSlots {K s : Nat} (hv : isValidSlot K s = true) : s < mNSlots K := by
  have hd : s / mStride K ≤ K := ((isValidSlot_iff K s).mp hv).1
  have hdm := Nat.div_add_mod s (mStride K)
  have hmod := Nat.mod_lt s (mStride_pos K)
  have hmul : (s / mStride K) * mStride K ≤ K * mStride K := Nat.mul_le_mul_right _ hd
  have hns : mNSlots K = K * mStride K + mStride K := by unfold mNSlots; ring
  have hcomm : mStride K * (s / mStride K) = (s / mStride K) * mStride K := Nat.mul_comm _ _
  omega

/-- Base-`B` 4-digit reconstruction of any `r < B^4`. -/
private lemma base4_decomp {B r : Nat} (hB : 0 < B) (hr : r < B ^ 4) :
    r = (r / B ^ 3) * B ^ 3 + ((r / B ^ 2) % B) * B ^ 2 + ((r / B) % B) * B + r % B := by
  have hB2 : 0 < B ^ 2 := pow_pos hB 2
  have hB3 : 0 < B ^ 3 := pow_pos hB 3
  have h1 := Nat.div_add_mod r B
  have h2 := Nat.div_add_mod (r / B) B
  have h3 := Nat.div_add_mod (r / B ^ 2) B
  have hd2 : (r / B) / B = r / B ^ 2 := by rw [Nat.div_div_eq_div_mul]; congr 1; ring
  have hd3 : (r / B ^ 2) / B = r / B ^ 3 := by rw [Nat.div_div_eq_div_mul, pow_succ B 2]
  rw [hd2] at h2
  rw [hd3] at h3
  have hpow2 : B ^ 2 = B * B := by ring
  have hpow3 : B ^ 3 = B * B * B := by ring
  nlinarith only [h1, h2, h3, hpow2, hpow3]

/-- Base-`B` 4-digit extraction for digits `< B`. -/
private lemma base4_digits {B e0 e1 e2 e3 : Nat}
    (h0 : e0 < B) (h1 : e1 < B) (h2 : e2 < B) (h3 : e3 < B) :
    let r := e0 * B ^ 3 + e1 * B ^ 2 + e2 * B + e3
    r / B ^ 3 = e0 ∧ (r / B ^ 2) % B = e1 ∧ (r / B) % B = e2 ∧ r % B = e3 := by
  intro r
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) h0
  have hB2 : 0 < B ^ 2 := pow_pos hB 2
  have hB3 : 0 < B ^ 3 := pow_pos hB 3
  have hlt1 : e3 < B := h3
  have hlt2 : e2 * B + e3 < B ^ 2 := by
    have : e2 + 1 ≤ B := h2
    have hpow : B ^ 2 = B * B := by ring
    nlinarith only [this, h3, hpow, hB]
  have hlt3 : e1 * B ^ 2 + e2 * B + e3 < B ^ 3 := by
    have : e1 + 1 ≤ B := h1
    have hpow : B ^ 3 = B * B ^ 2 := by ring
    nlinarith only [this, hlt2, hpow, hB2]
  have hr1 : r = (e0 * B ^ 2 + e1 * B + e2) * B + e3 := by dsimp only [r]; ring
  have hr2 : r = (e0 * B + e1) * B ^ 2 + (e2 * B + e3) := by dsimp only [r]; ring
  have hr3 : r = e0 * B ^ 3 + (e1 * B ^ 2 + e2 * B + e3) := by dsimp only [r]; ring
  have hq3 : r / B ^ 3 = e0 := by
    rw [hr3, Nat.mul_comm e0, Nat.mul_add_div hB3, Nat.div_eq_of_lt hlt3, add_zero]
  have hq2 : r / B ^ 2 = e0 * B + e1 := by
    rw [hr2, Nat.mul_comm _ (B ^ 2), Nat.mul_add_div hB2, Nat.div_eq_of_lt hlt2, add_zero]
  have hq1 : r / B = e0 * B ^ 2 + e1 * B + e2 := by
    rw [hr1, Nat.mul_comm _ B, Nat.mul_add_div hB, Nat.div_eq_of_lt hlt1, add_zero]
  refine ⟨hq3, ?_, ?_, ?_⟩
  · rw [hq2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h1]
  · rw [hq1]
    have hrew : e0 * B ^ 2 + e1 * B + e2 = (e0 * B + e1) * B + e2 := by ring
    rw [hrew, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2]
  · rw [hr1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h3]

lemma mStride_le_pow4 (K : Nat) : mStride K ≤ (K + 1) ^ 4 := by
  unfold mStride
  have h1 : (K + 1) ^ 4 = K * (K + 1) ^ 3 + (K + 1) ^ 3 := by ring
  have h2 : 1 ≤ (K + 1) ^ 3 := Nat.one_le_pow 3 (K + 1) (Nat.succ_pos K)
  omega

lemma slot_decomp {K s : Nat} (hv : isValidSlot K s = true) :
    s = slotOfExps K (slotExp K s 0) (slotExp K s 1) (slotExp K s 2)
      (slotExp K s 3) (slotExp K s 4) ∧
    slotExp K s 0 + slotExp K s 1 + slotExp K s 2 + slotExp K s 3 + slotExp K s 4 =
      slotDeg K s := by
  have ⟨_, hsum⟩ := (isValidSlot_iff K s).mp hv
  have hsum_eq :
      slotExp K s 0 + slotExp K s 1 + slotExp K s 2 + slotExp K s 3 + slotExp K s 4 =
        slotDeg K s := by
    simp only [slotExp]; omega
  refine ⟨?_, hsum_eq⟩
  unfold slotOfExps
  rw [hsum_eq]
  have hr_lt : s % mStride K < (K + 1) ^ 4 :=
    lt_of_lt_of_le (Nat.mod_lt s (mStride_pos K)) (mStride_le_pow4 K)
  have hdec := base4_decomp (mBase_pos K) hr_lt
  have hdm := Nat.div_add_mod s (mStride K)
  simp only [slotExp, slotE0, slotE1, slotE2, slotE3, slotDeg] at hdec ⊢
  have hcomm : mStride K * (s / mStride K) = (s / mStride K) * mStride K := Nat.mul_comm _ _
  omega

lemma slotOfExps_spec {K e0 e1 e2 e3 e4 : Nat}
    (hd : e0 + e1 + e2 + e3 + e4 ≤ K) :
    let s := slotOfExps K e0 e1 e2 e3 e4
    s < mNSlots K ∧ isValidSlot K s = true ∧
    slotDeg K s = e0 + e1 + e2 + e3 + e4 ∧
    slotExp K s 0 = e0 ∧ slotExp K s 1 = e1 ∧ slotExp K s 2 = e2 ∧
    slotExp K s 3 = e3 ∧ slotExp K s 4 = e4 := by
  intro s
  set d := e0 + e1 + e2 + e3 + e4
  set B := K + 1
  set rem := e0 * B ^ 3 + e1 * B ^ 2 + e2 * B + e3
  have hrem_lt : rem < mStride K := by
    unfold mStride
    have hB1 : 1 ≤ B := Nat.succ_pos K
    have hB2 : B ≤ B ^ 2 := by nlinarith only [hB1]
    have hB3 : B ^ 2 ≤ B ^ 3 := by nlinarith only [hB1, hB2]
    have h1 : e3 ≤ e3 * B ^ 3 := Nat.le_mul_of_pos_right _ (pow_pos hB1 3)
    have h2 : e2 * B ≤ e2 * B ^ 3 := Nat.mul_le_mul_left _ (le_trans hB2 hB3)
    have h3 : e1 * B ^ 2 ≤ e1 * B ^ 3 := Nat.mul_le_mul_left _ hB3
    have h4 : (e0 + e1 + e2 + e3) * B ^ 3 ≤ K * B ^ 3 := Nat.mul_le_mul_right _ (by omega)
    have hdist : (e0 + e1 + e2 + e3) * B ^ 3 =
        e0 * B ^ 3 + e1 * B ^ 3 + e2 * B ^ 3 + e3 * B ^ 3 := by ring
    dsimp only [rem, B] at *; omega
  have hs_eq : s = d * mStride K + rem := by dsimp only [s, slotOfExps, d, rem, B]; ring
  have hdeg : slotDeg K s = d := by
    unfold slotDeg
    rw [hs_eq, Nat.mul_comm d, Nat.mul_add_div (mStride_pos K), Nat.div_eq_of_lt hrem_lt, add_zero]
  have hmod : s % mStride K = rem := by
    rw [hs_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
  have hdig := base4_digits (B := B) (e0 := e0) (e1 := e1) (e2 := e2) (e3 := e3)
    (by omega) (by omega) (by omega) (by omega)
  have he0 : slotE0 K s = e0 := by unfold slotE0; rw [hmod]; exact hdig.1
  have he1 : slotE1 K s = e1 := by unfold slotE1; rw [hmod]; exact hdig.2.1
  have he2 : slotE2 K s = e2 := by unfold slotE2; rw [hmod]; exact hdig.2.2.1
  have he3 : slotE3 K s = e3 := by unfold slotE3; rw [hmod]; exact hdig.2.2.2
  have hv : isValidSlot K s = true := by
    rw [isValidSlot_iff, hdeg, he0, he1, he2, he3]
    exact ⟨hd, by dsimp only [d]; omega⟩
  refine ⟨valid_slot_lt_nSlots hv, hv, hdeg, he0, he1, he2, he3, ?_⟩
  simp only [slotExp, hdeg, he0, he1, he2, he3]; dsimp only [d]; omega

/-- Convolution closure: adding two valid slots gives the exact product monomial slot when
`deg s1 + deg s2 ≤ K`, and overflows `≥ mNSlots K` when `deg s1 + deg s2 > K`. -/
lemma valid_add_closed {K s1 s2 : Nat}
    (hv1 : isValidSlot K s1 = true) (hv2 : isValidSlot K s2 = true) :
    (slotDeg K s1 + slotDeg K s2 ≤ K →
      s1 + s2 < mNSlots K ∧ isValidSlot K (s1 + s2) = true ∧
      slotDeg K (s1 + s2) = slotDeg K s1 + slotDeg K s2 ∧
      (∀ i : Fin 5, slotExp K (s1 + s2) i = slotExp K s1 i + slotExp K s2 i) ∧
      ∀ z : Fin 5 → ℝ, monVal K (s1 + s2) z = monVal K s1 z * monVal K s2 z) ∧
    (K < slotDeg K s1 + slotDeg K s2 → mNSlots K ≤ s1 + s2) := by
  have ⟨hd1, hs1⟩ := slot_decomp hv1
  have ⟨hd2, hs2⟩ := slot_decomp hv2
  constructor
  · intro hle
    have hsum : (slotExp K s1 0 + slotExp K s2 0) + (slotExp K s1 1 + slotExp K s2 1) +
        (slotExp K s1 2 + slotExp K s2 2) + (slotExp K s1 3 + slotExp K s2 3) +
        (slotExp K s1 4 + slotExp K s2 4) ≤ K := by omega
    have hadd : s1 + s2 = slotOfExps K
        (slotExp K s1 0 + slotExp K s2 0) (slotExp K s1 1 + slotExp K s2 1)
        (slotExp K s1 2 + slotExp K s2 2) (slotExp K s1 3 + slotExp K s2 3)
        (slotExp K s1 4 + slotExp K s2 4) := by
      conv_lhs => rw [hd1, hd2]
      unfold slotOfExps; ring
    have hsp := slotOfExps_spec hsum
    rw [← hadd] at hsp
    have hexp : ∀ i : Fin 5, slotExp K (s1 + s2) i = slotExp K s1 i + slotExp K s2 i := by
      intro i; fin_cases i
      · exact hsp.2.2.2.1
      · exact hsp.2.2.2.2.1
      · exact hsp.2.2.2.2.2.1
      · exact hsp.2.2.2.2.2.2.1
      · exact hsp.2.2.2.2.2.2.2
    refine ⟨hsp.1, hsp.2.1, by rw [hsp.2.2.1]; omega, hexp, fun z => ?_⟩
    unfold monVal
    rw [hexp 0, hexp 1, hexp 2, hexp 3, hexp 4, pow_add, pow_add, pow_add, pow_add, pow_add]
    ring
  · intro hgt
    have h1 : slotDeg K s1 * mStride K ≤ s1 := by
      unfold slotDeg; rw [Nat.mul_comm]; exact Nat.mul_div_le s1 (mStride K)
    have h2 : slotDeg K s2 * mStride K ≤ s2 := by
      unfold slotDeg; rw [Nat.mul_comm]; exact Nat.mul_div_le s2 (mStride K)
    have h3 : (K + 1) * mStride K ≤ (slotDeg K s1 + slotDeg K s2) * mStride K :=
      Nat.mul_le_mul_right _ hgt
    have h4 : (slotDeg K s1 + slotDeg K s2) * mStride K =
        slotDeg K s1 * mStride K + slotDeg K s2 * mStride K := by ring
    unfold mNSlots; omega

/-- Adding `k * mDelta K ax` to a valid slot `t` with `deg t + k ≤ K` yields the valid slot
with exponent `ax` incremented by `k`. -/
lemma valid_add_delta_closed {K t k : Nat} (ax : Fin 5)
    (hv : isValidSlot K t = true) (hdeg : slotDeg K t + k ≤ K) :
    t + k * mDelta K ax < mNSlots K ∧ isValidSlot K (t + k * mDelta K ax) = true ∧
    slotDeg K (t + k * mDelta K ax) = slotDeg K t + k ∧
    ∀ i : Fin 5, slotExp K (t + k * mDelta K ax) i =
      if i = ax then slotExp K t ax + k else slotExp K t i := by
  have ⟨hd, hs⟩ := slot_decomp hv
  let e (i : Fin 5) : Nat := if i = ax then slotExp K t ax + k else slotExp K t i
  have hax : ax = 0 ∨ ax = 1 ∨ ax = 2 ∨ ax = 3 ∨ ax = 4 := by
    fin_cases ax <;> simp
  have hsum_e : e 0 + e 1 + e 2 + e 3 + e 4 = slotDeg K t + k := by
    rcases hax with rfl | rfl | rfl | rfl | rfl <;>
      simp only [e, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> omega
  have hadd : t + k * mDelta K ax = slotOfExps K (e 0) (e 1) (e 2) (e 3) (e 4) := by
    conv_lhs => rw [hd]
    rcases hax with rfl | rfl | rfl | rfl | rfl <;>
      simp only [e, mDelta, slotOfExps, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> ring
  have hle_sum : e 0 + e 1 + e 2 + e 3 + e 4 ≤ K := by rw [hsum_e]; exact hdeg
  have hsp := slotOfExps_spec (e0 := e 0) (e1 := e 1) (e2 := e 2) (e3 := e 3) (e4 := e 4) hle_sum
  rw [← hadd] at hsp
  refine ⟨hsp.1, hsp.2.1, by rw [hsp.2.2.1, hsum_e], fun i => ?_⟩
  fin_cases i
  · exact hsp.2.2.2.1
  · exact hsp.2.2.2.2.1
  · exact hsp.2.2.2.2.2.1
  · exact hsp.2.2.2.2.2.2.1
  · exact hsp.2.2.2.2.2.2.2

/-- Subtracting `k * mDelta K ax` from a valid slot `s` with `k ≤ slotExp K s ax` yields the
valid slot with exponent `ax` decremented by `k`. -/
lemma valid_sub_delta_closed {K s k : Nat} (ax : Fin 5)
    (hv : isValidSlot K s = true) (hk : k ≤ slotExp K s ax) :
    k * mDelta K ax ≤ s ∧ isValidSlot K (s - k * mDelta K ax) = true ∧
    slotDeg K (s - k * mDelta K ax) = slotDeg K s - k ∧
    ∀ i : Fin 5, slotExp K (s - k * mDelta K ax) i =
      if i = ax then slotExp K s ax - k else slotExp K s i := by
  have ⟨hd, hs⟩ := slot_decomp hv
  have hdegK : slotDeg K s ≤ K := ((isValidSlot_iff K s).mp hv).1
  let e (i : Fin 5) : Nat := if i = ax then slotExp K s ax - k else slotExp K s i
  have hax : ax = 0 ∨ ax = 1 ∨ ax = 2 ∨ ax = 3 ∨ ax = 4 := by
    fin_cases ax <;> simp
  have hsum_e : e 0 + e 1 + e 2 + e 3 + e 4 = slotDeg K s - k := by
    rcases hax with rfl | rfl | rfl | rfl | rfl <;>
      simp only [e, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;> omega
  have hle_sum : e 0 + e 1 + e 2 + e 3 + e 4 ≤ K := by omega
  set t := slotOfExps K (e 0) (e 1) (e 2) (e 3) (e 4)
  have hadd_eq : t + k * mDelta K ax = s := by
    rw [hd]
    dsimp only [t, slotOfExps]
    rcases hax with rfl | rfl | rfl | rfl | rfl
    · simp only [e, mDelta, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      have h0 : slotExp K s 0 - k + k = slotExp K s 0 := Nat.sub_add_cancel hk
      conv_rhs => rw [← h0]
      ring
    · simp only [e, mDelta, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      have h1 : slotExp K s 1 - k + k = slotExp K s 1 := Nat.sub_add_cancel hk
      conv_rhs => rw [← h1]
      ring
    · simp only [e, mDelta, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      have h2 : slotExp K s 2 - k + k = slotExp K s 2 := Nat.sub_add_cancel hk
      conv_rhs => rw [← h2]
      ring
    · simp only [e, mDelta, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      have h3 : slotExp K s 3 - k + k = slotExp K s 3 := Nat.sub_add_cancel hk
      conv_rhs => rw [← h3]
      ring
    · simp only [e, mDelta, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      have h4 : slotExp K s 4 - k + k = slotExp K s 4 := Nat.sub_add_cancel hk
      conv_rhs => rw [← h4]
      ring
  have ht_eq : s - k * mDelta K ax = t := by omega
  have hsp := slotOfExps_spec hle_sum
  change t < mNSlots K ∧ isValidSlot K t = true ∧
    slotDeg K t = e 0 + e 1 + e 2 + e 3 + e 4 ∧
    slotExp K t 0 = e 0 ∧ slotExp K t 1 = e 1 ∧ slotExp K t 2 = e 2 ∧
    slotExp K t 3 = e 3 ∧ slotExp K t 4 = e 4 at hsp
  refine ⟨by omega, by rw [ht_eq]; exact hsp.2.1, by rw [ht_eq, hsp.2.2.1, hsum_e], fun i => ?_⟩
  rw [ht_eq]
  fin_cases i
  · exact hsp.2.2.2.1
  · exact hsp.2.2.2.2.1
  · exact hsp.2.2.2.2.2.1
  · exact hsp.2.2.2.2.2.2.1
  · exact hsp.2.2.2.2.2.2.2

/-- Basic monomial value lemmas. -/
lemma monVal_abs_le_one (K s : Nat) {z : Fin 5 → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    |monVal K s z| ≤ 1 := by
  unfold monVal
  simp only [abs_mul, abs_pow]
  have h0 : |z 0| ^ slotExp K s 0 ≤ 1 := pow_le_one₀ (abs_nonneg _) (hz 0)
  have h1 : |z 1| ^ slotExp K s 1 ≤ 1 := pow_le_one₀ (abs_nonneg _) (hz 1)
  have h2 : |z 2| ^ slotExp K s 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) (hz 2)
  have h3 : |z 3| ^ slotExp K s 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) (hz 3)
  have h4 : |z 4| ^ slotExp K s 4 ≤ 1 := pow_le_one₀ (abs_nonneg _) (hz 4)
  have p0 : 0 ≤ |z 0| ^ slotExp K s 0 := by positivity
  have p1 : 0 ≤ |z 1| ^ slotExp K s 1 := by positivity
  have p2 : 0 ≤ |z 2| ^ slotExp K s 2 := by positivity
  have p3 : 0 ≤ |z 3| ^ slotExp K s 3 := by positivity
  have p4 : 0 ≤ |z 4| ^ slotExp K s 4 := by positivity
  have m1 : |z 0| ^ slotExp K s 0 * |z 1| ^ slotExp K s 1 ≤ 1 := by nlinarith only [h0, h1, p0, p1]
  have m2 : |z 0| ^ slotExp K s 0 * |z 1| ^ slotExp K s 1 * |z 2| ^ slotExp K s 2 ≤ 1 := by
    nlinarith only [m1, h2, p0, p1, p2]
  have m3 : |z 0| ^ slotExp K s 0 * |z 1| ^ slotExp K s 1 * |z 2| ^ slotExp K s 2 *
      |z 3| ^ slotExp K s 3 ≤ 1 := by nlinarith only [m2, h3, p0, p1, p2, p3]
  nlinarith only [m3, h4, p0, p1, p2, p3, p4]

lemma valid_zero (K : Nat) : isValidSlot K 0 = true := by
  have h := (slotOfExps_spec (K := K) (e0 := 0) (e1 := 0) (e2 := 0) (e3 := 0) (e4 := 0)
    (Nat.zero_le K)).2.1
  simpa [slotOfExps] using h

lemma valid_deg0_eq_zero {K s : Nat} (hv : isValidSlot K s = true) (hd : slotDeg K s = 0) :
    s = 0 := by
  have ⟨hdec, hsum⟩ := slot_decomp hv
  rw [hd] at hsum
  have h0 : slotExp K s 0 = 0 := by omega
  have h1 : slotExp K s 1 = 0 := by omega
  have h2 : slotExp K s 2 = 0 := by omega
  have h3 : slotExp K s 3 = 0 := by omega
  have h4 : slotExp K s 4 = 0 := by omega
  rw [hdec, h0, h1, h2, h3, h4]; simp [slotOfExps]

lemma monVal_zero (K : Nat) (z : Fin 5 → ℝ) : monVal K 0 z = 1 := by
  have h := slotOfExps_spec (K := K) (e0 := 0) (e1 := 0) (e2 := 0) (e3 := 0) (e4 := 0)
    (Nat.zero_le K)
  have h0 : slotOfExps K 0 0 0 0 0 = 0 := by simp [slotOfExps]
  rw [h0] at h
  unfold monVal
  rw [h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2]
  ring

lemma valid_delta {K : Nat} (hK : 1 ≤ K) (i : Fin 5) :
    mDelta K i < mNSlots K ∧ isValidSlot K (mDelta K i) = true ∧
    slotDeg K (mDelta K i) = 1 ∧ ∀ z : Fin 5 → ℝ, monVal K (mDelta K i) z = z i := by
  have h := valid_add_delta_closed (K := K) (t := 0) (k := 1) i (valid_zero K)
    (by simp [slotDeg]; omega)
  have h0 := slotOfExps_spec (K := K) (e0 := 0) (e1 := 0) (e2 := 0) (e3 := 0) (e4 := 0)
    (Nat.zero_le K)
  have hz : slotOfExps K 0 0 0 0 0 = 0 := by simp [slotOfExps]
  rw [hz] at h0
  simp only [zero_add, one_mul] at h
  refine ⟨h.1, h.2.1, by rw [h.2.2.1]; simp [slotDeg], fun z => ?_⟩
  unfold monVal
  rw [h.2.2.2 0, h.2.2.2 1, h.2.2.2 2, h.2.2.2 3, h.2.2.2 4]
  fin_cases i <;> simp [h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1,
    h0.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2]

lemma valid_diag {K : Nat} (hK : 2 ≤ K) (i : Fin 5) :
    mDiag K i < mNSlots K ∧ isValidSlot K (mDiag K i) = true ∧
    slotDeg K (mDiag K i) = 2 ∧ ∀ z : Fin 5 → ℝ, monVal K (mDiag K i) z = z i ^ 2 := by
  have h := valid_add_delta_closed (K := K) (t := 0) (k := 2) i (valid_zero K)
    (by simp [slotDeg]; omega)
  have h0 := slotOfExps_spec (K := K) (e0 := 0) (e1 := 0) (e2 := 0) (e3 := 0) (e4 := 0)
    (Nat.zero_le K)
  have hz : slotOfExps K 0 0 0 0 0 = 0 := by simp [slotOfExps]
  rw [hz] at h0
  simp only [zero_add] at h
  change mDiag K i < mNSlots K ∧ isValidSlot K (mDiag K i) = true ∧
    slotDeg K (mDiag K i) = 2 ∧ ∀ z : Fin 5 → ℝ, monVal K (mDiag K i) z = z i ^ 2
  refine ⟨h.1, h.2.1, by unfold mDiag; rw [h.2.2.1]; simp [slotDeg], fun z => ?_⟩
  unfold monVal mDiag
  rw [h.2.2.2 0, h.2.2.2 1, h.2.2.2 2, h.2.2.2 3, h.2.2.2 4]
  fin_cases i <;> simp [h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1,
    h0.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2]

lemma mDiag_injective {K : Nat} (hK : 2 ≤ K) : Function.Injective (mDiag K) := by
  intro i j hij
  have h1 := valid_add_delta_closed (K := K) (t := 0) (k := 2) i (valid_zero K)
    (by simp [slotDeg]; omega)
  have h2 := valid_add_delta_closed (K := K) (t := 0) (k := 2) j (valid_zero K)
    (by simp [slotDeg]; omega)
  have h0 := slotOfExps_spec (K := K) (e0 := 0) (e1 := 0) (e2 := 0) (e3 := 0) (e4 := 0)
    (Nat.zero_le K)
  have hz : slotOfExps K 0 0 0 0 0 = 0 := by simp [slotOfExps]
  rw [hz] at h0
  simp only [zero_add] at h1 h2
  by_contra hne
  have heq : slotExp K (mDiag K i) i = slotExp K (mDiag K j) i :=
    congrArg (fun s => slotExp K s i) hij
  unfold mDiag at heq
  rw [h1.2.2.2 i, h2.2.2.2 i] at heq
  simp only [↓reduceIte, hne] at heq
  have hi0 : slotExp K 0 i = 0 := by
    fin_cases i
    · exact h0.2.2.2.1
    · exact h0.2.2.2.2.1
    · exact h0.2.2.2.2.2.1
    · exact h0.2.2.2.2.2.2.1
    · exact h0.2.2.2.2.2.2.2
  omega

/-- Tail-recursive builder for exponent-splitting masks (zero list allocation). -/
def mkExpMaskAux (K : Nat) (ax : Fin 5) (r : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc =>
    let acc' :=
      if isValidSlot K n && (slotExp K n ax).beq r then
        Nat.lor acc (Nat.shiftLeft ALL_SLOT (Nat.mul n SW))
      else acc
    mkExpMaskAux K ax r n acc'

/-- Exponent-splitting bitmask selecting all valid slots `< mNSlots K` with `slotExp K s ax = r`. -/
def mkExpMask (K : Nat) (ax : Fin 5) (r : Nat) : Nat :=
  mkExpMaskAux K ax r (mNSlots K) 0

private lemma mkExpMaskAux_spec (K : Nat) (ax : Fin 5) (r N : Nat) :
    ∀ (n acc : Nat), n ≤ N → acc < 2 ^ (N * SW) →
      mkExpMaskAux K ax r n acc < 2 ^ (N * SW) ∧
      ∀ s, slot (mkExpMaskAux K ax r n acc) s =
        if s < n ∧ isValidSlot K s = true ∧ slotExp K s ax = r
        then 2 ^ SW - 1 else slot acc s := by
  intro n
  induction n with
  | zero =>
    intro acc _ hacc
    exact ⟨hacc, fun s => by simp [mkExpMaskAux]⟩
  | succ n ih =>
    intro acc hn hacc
    unfold mkExpMaskAux
    by_cases hcond : (isValidSlot K n && (slotExp K n ax).beq r) = true
    · simp only [hcond, ↓reduceIte]
      have hshift_lt : ALL_SLOT * 2 ^ (n * SW) < 2 ^ (N * SW) := by
        rw [ALL_SLOT_eq]
        have h1 : (2 ^ SW - 1) * 2 ^ (n * SW) < 2 ^ SW * 2 ^ (n * SW) :=
          Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (by positivity) Nat.zero_lt_one) (by positivity)
        have h2 : 2 ^ SW * 2 ^ (n * SW) = 2 ^ ((n + 1) * SW) := by
          rw [← pow_add]; congr 1; ring
        have h3 : 2 ^ ((n + 1) * SW) ≤ 2 ^ (N * SW) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right SW hn)
        omega
      have hacc'_lt : Nat.lor acc (Nat.shiftLeft ALL_SLOT (Nat.mul n SW)) < 2 ^ (N * SW) := by
        rw [nat_lor_eq, nat_shl_eq, nat_mul_eq]
        exact Nat.or_lt_two_pow hacc hshift_lt
      obtain ⟨hlt, hslot⟩ := ih _ (by omega) hacc'_lt
      refine ⟨hlt, fun s => ?_⟩
      rw [hslot s, nat_lor_eq, nat_shl_eq, nat_mul_eq, slot_lor, slot_allSlot_shl]
      simp only [Bool.and_eq_true, Nat.beq_eq] at hcond
      by_cases hsn : s < n
      · have hne : s ≠ n := by omega
        have hsn1 : s < n + 1 := by omega
        simp [hsn, hsn1, hne]
      · by_cases hseq : s = n
        · subst hseq
          have h1 : s < s + 1 := Nat.lt_succ_self s
          have h2 : ¬ s < s := Nat.lt_irrefl s
          simp only [h2, false_and, ↓reduceIte, h1, hcond.1, hcond.2, and_self]
          apply Nat.eq_of_testBit_eq; intro j
          rw [Nat.testBit_or, Nat.testBit_two_pow_sub_one]
          by_cases hj : j < SW
          · simp [hj]
          · have hlt_s := slot_lt acc s
            have hf : (slot acc s).testBit j = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt_s
                (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hj)))
            simp [hj, hf]
        · have hnot1 : ¬ s < n + 1 := by omega
          simp [hsn, hnot1, hseq]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hlt, hslot⟩ := ih acc (by omega) hacc
      refine ⟨hlt, fun s => ?_⟩
      rw [hslot s]
      by_cases hsn : s < n
      · have hsn1 : s < n + 1 := by omega
        simp [hsn, hsn1]
      · by_cases hseq : s = n
        · subst hseq
          have h2 : ¬ s < s := Nat.lt_irrefl s
          simp only [h2, false_and, ↓reduceIte]
          have hnotc : ¬ (isValidSlot K s = true ∧ slotExp K s ax = r) := by
            intro h
            have ht : (isValidSlot K s && (slotExp K s ax).beq r) = true := by
              simp [h.1, h.2]
            exact hcond ht
          have hnotall : ¬ (s < s + 1 ∧ isValidSlot K s = true ∧ slotExp K s ax = r) :=
            fun h => hnotc h.2
          simp only [hnotall, ↓reduceIte]
        · have hnot1 : ¬ s < n + 1 := by omega
          simp [hsn, hnot1]

lemma mkExpMask_spec (K : Nat) (ax : Fin 5) (r : Nat) :
    mkExpMask K ax r < 2 ^ (mNSlots K * SW) ∧
    ∀ s, slot (mkExpMask K ax r) s =
      if s < mNSlots K ∧ isValidSlot K s = true ∧ slotExp K s ax = r then 2 ^ SW - 1 else 0 := by
  have h := mkExpMaskAux_spec K ax r (mNSlots K) (mNSlots K) 0 le_rfl (by positivity)
  refine ⟨h.1, fun s => ?_⟩
  unfold mkExpMask
  rw [h.2 s, slot_zero]

/-- Tail-recursive valid-monomial counter (zero recursion limit in `decide +kernel`). -/
def countValidAux (K : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => countValidAux K n (if isValidSlot K n then acc + 1 else acc)

private lemma countValidAux_eq (K : Nat) :
    ∀ (n acc : Nat),
      ((Finset.range n).filter (fun s => isValidSlot K s = true)).card + acc =
        countValidAux K n acc := by
  intro n
  induction n with
  | zero => intro acc; simp [countValidAux]
  | succ n ih =>
    intro acc
    rw [Finset.range_add_one, Finset.filter_insert, countValidAux]
    by_cases hv : isValidSlot K n = true
    · have hnm : n ∉ (Finset.range n).filter (fun s => isValidSlot K s = true) := by
        simp [Finset.mem_filter, Finset.mem_range]
      simp only [hv, ↓reduceIte, Finset.card_insert_of_notMem hnm]
      have := ih (acc + 1)
      omega
    · simp only [hv, ↓reduceIte, Bool.false_eq_true]
      exact ih acc

lemma card_valid_eq_countValid (K : Nat) :
    ((Finset.range (mNSlots K)).filter (fun s => isValidSlot K s = true)).card =
      countValidAux K (mNSlots K) 0 := by
  have := countValidAux_eq K (mNSlots K) 0
  omega

/-- Precomputed exponent masks `r = 0..4` for one coordinate axis. -/
structure AxisMasks where
  m0 : Nat
  m1 : Nat
  m2 : Nat
  m3 : Nat
  m4 : Nat

@[inline] def AxisMasks.get (am : AxisMasks) : Nat → Nat
  | 0 => am.m0
  | 1 => am.m1
  | 2 => am.m2
  | 3 => am.m3
  | 4 => am.m4
  | _ => 0

/-- Precomputed SWAR configuration for degree `K ∈ {2, 3, 4}`. -/
structure SwarCfg where
  K : Nat
  nSlotsVal : Nat
  strideVal : Nat
  nMon : Nat
  topMask : Nat
  loMask : Nat
  keepMask : Nat
  keepKMask : Nat
  limMask : Nat
  onesDeg : Nat
  delta0 : Nat
  delta1 : Nat
  delta2 : Nat
  delta3 : Nat
  delta4 : Nat
  diag0 : Nat
  diag1 : Nat
  diag2 : Nat
  diag3 : Nat
  diag4 : Nat
  am0 : AxisMasks
  am1 : AxisMasks
  am2 : AxisMasks
  am3 : AxisMasks
  am4 : AxisMasks

@[inline] def SwarCfg.delta (cfg : SwarCfg) (ax : Fin 5) : Nat :=
  match ax with
  | ⟨0, _⟩ => cfg.delta0
  | ⟨1, _⟩ => cfg.delta1
  | ⟨2, _⟩ => cfg.delta2
  | ⟨3, _⟩ => cfg.delta3
  | ⟨4, _⟩ => cfg.delta4

@[inline] def SwarCfg.diag (cfg : SwarCfg) (i : Fin 5) : Nat :=
  match i with
  | ⟨0, _⟩ => cfg.diag0
  | ⟨1, _⟩ => cfg.diag1
  | ⟨2, _⟩ => cfg.diag2
  | ⟨3, _⟩ => cfg.diag3
  | ⟨4, _⟩ => cfg.diag4

@[inline] def SwarCfg.expMask (cfg : SwarCfg) (ax : Fin 5) (r : Nat) : Nat :=
  match ax with
  | ⟨0, _⟩ => cfg.am0.get r
  | ⟨1, _⟩ => cfg.am1.get r
  | ⟨2, _⟩ => cfg.am2.get r
  | ⟨3, _⟩ => cfg.am3.get r
  | ⟨4, _⟩ => cfg.am4.get r

/-- Validity specification for a precomputed `SwarCfg`. -/
structure SwarCfg.Valid (cfg : SwarCfg) : Prop where
  hK_ge : 2 ≤ cfg.K
  hK_le : cfg.K ≤ 4
  hnSlots : cfg.nSlotsVal = mNSlots cfg.K
  hstride : cfg.strideVal = mStride cfg.K
  hnMon : ((Finset.range (mNSlots cfg.K)).filter (fun s => isValidSlot cfg.K s = true)).card ≤
    cfg.nMon
  htop_lt : cfg.topMask < 2 ^ (mNSlots cfg.K * SW)
  htop : ∀ s, slot cfg.topMask s = if s < mNSlots cfg.K then 2 ^ SW1 else 0
  hlo_lt : cfg.loMask < 2 ^ (mNSlots cfg.K * SW)
  hlo : ∀ s, slot cfg.loMask s = if s < mNSlots cfg.K then 2 ^ SW1 - 1 else 0
  hkeep_lt : cfg.keepMask < 2 ^ (mNSlots cfg.K * SW)
  hkeep : ∀ s, slot cfg.keepMask s = if s < mNSlots cfg.K then 2 ^ KEEP_BITS - 1 else 0
  hkeepK_lt : cfg.keepKMask < 2 ^ (mNSlots cfg.K * SW)
  hkeepK : ∀ s, slot cfg.keepKMask s = if s < mNSlots cfg.K then 2 ^ (SW - cfg.K) - 1 else 0
  hlim : cfg.limMask = 2 ^ (mNSlots cfg.K * SW) - 1
  hones_lt : cfg.onesDeg < 2 ^ (mStride cfg.K * SW)
  hones : ∀ j, slot cfg.onesDeg j = if j < mStride cfg.K then 1 else 0
  hdelta : ∀ ax : Fin 5, cfg.delta ax = mDelta cfg.K ax
  hdiag : ∀ i : Fin 5, cfg.diag i = mDiag cfg.K i
  hexp_lt : ∀ (ax : Fin 5) (r : Nat), r ≤ cfg.K → cfg.expMask ax r < 2 ^ (mNSlots cfg.K * SW)
  hexp : ∀ (ax : Fin 5) (r : Nat), r ≤ cfg.K → ∀ s, slot (cfg.expMask ax r) s =
    if s < mNSlots cfg.K ∧ isValidSlot cfg.K s = true ∧ slotExp cfg.K s ax = r
    then 2 ^ SW - 1 else 0

/-- Build a `SwarCfg` for degree `K ∈ {2, 3, 4}` (`2^logN ≥ mNSlots K`, `2^logS ≥ mStride K`). -/
def mkSwarCfg (K logN logS nMon : Nat) : SwarCfg :=
  let ns := mNSlots K
  let st := mStride K
  let mkA (ax : Fin 5) : AxisMasks :=
    ⟨mkExpMask K ax 0, mkExpMask K ax 1, mkExpMask K ax 2,
      if 3 ≤ K then mkExpMask K ax 3 else 0,
      if 4 ≤ K then mkExpMask K ax 4 else 0⟩
  { K := K
    nSlotsVal := ns
    strideVal := st
    nMon := nMon
    topMask := repSlotsN logN ns SW_HALF
    loMask := repSlotsN logN ns (Nat.sub SW_HALF 1)
    keepMask := repSlotsN logN ns (Nat.sub (Nat.shiftLeft 1 KEEP_BITS) 1)
    keepKMask := repSlotsN logN ns (Nat.sub (Nat.shiftLeft 1 (SW - K)) 1)
    limMask := Nat.sub (Nat.shiftLeft 1 (Nat.mul ns SW)) 1
    onesDeg := repSlotsN logS st 1
    delta0 := mDelta K 0
    delta1 := mDelta K 1
    delta2 := mDelta K 2
    delta3 := mDelta K 3
    delta4 := mDelta K 4
    diag0 := mDiag K 0
    diag1 := mDiag K 1
    diag2 := mDiag K 2
    diag3 := mDiag K 3
    diag4 := mDiag K 4
    am0 := mkA 0
    am1 := mkA 1
    am2 := mkA 2
    am3 := mkA 3
    am4 := mkA 4 }

lemma mkSwarCfg_valid (K logN logS nMon : Nat)
    (hK_ge : 2 ≤ K) (hK_le : K ≤ 4)
    (hlogN : mNSlots K ≤ 2 ^ logN) (hlogS : mStride K ≤ 2 ^ logS)
    (hnMon : ((Finset.range (mNSlots K)).filter (fun s => isValidSlot K s = true)).card ≤ nMon) :
    (mkSwarCfg K logN logS nMon).Valid := by
  have hHalf_lt : SW_HALF < 2 ^ SW := by
    rw [SW_HALF_eq]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by decide)
  have hLo_eq : Nat.sub SW_HALF 1 = 2 ^ SW1 - 1 := by rw [nat_sub_eq, SW_HALF_eq]
  have hLo_lt : Nat.sub SW_HALF 1 < 2 ^ SW := by
    rw [hLo_eq]; exact lt_of_le_of_lt (Nat.sub_le _ _) (by rw [← SW_HALF_eq]; exact hHalf_lt)
  have hKeep_eq : Nat.sub (Nat.shiftLeft 1 KEEP_BITS) 1 = 2 ^ KEEP_BITS - 1 := by
    rw [nat_sub_eq, nat_shl_eq, one_mul]
  have hKeep_lt : Nat.sub (Nat.shiftLeft 1 KEEP_BITS) 1 < 2 ^ SW := by
    rw [hKeep_eq]
    exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right Nat.one_lt_two (by decide))
  have hKeepK_eq : Nat.sub (Nat.shiftLeft 1 (SW - K)) 1 = 2 ^ (SW - K) - 1 := by
    rw [nat_sub_eq, nat_shl_eq, one_mul]
  have hKeepK_lt : Nat.sub (Nat.shiftLeft 1 (SW - K)) 1 < 2 ^ SW := by
    rw [hKeepK_eq]
    have hltK : SW - K < SW := by unfold SW; omega
    exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right Nat.one_lt_two hltK)
  have hOne_lt : (1 : Nat) < 2 ^ SW := by
    have : 2 ^ 0 < 2 ^ SW := Nat.pow_lt_pow_right Nat.one_lt_two (by decide)
    simp
  have htop := repSlotsN_spec hlogN hHalf_lt
  have hlo := repSlotsN_spec hlogN hLo_lt
  have hkeep := repSlotsN_spec hlogN hKeep_lt
  have hkeepK := repSlotsN_spec hlogN hKeepK_lt
  have hones := repSlotsN_spec hlogS hOne_lt
  have hexp_eq : ∀ (ax : Fin 5) (r : Nat), r ≤ K →
      (mkSwarCfg K logN logS nMon).expMask ax r = mkExpMask K ax r := by
    intro ax r hr
    fin_cases ax <;> (
      rcases r with _ | _ | _ | _ | _ | r
      · rfl
      · rfl
      · rfl
      · simp [mkSwarCfg, SwarCfg.expMask, AxisMasks.get, hr]
      · simp [mkSwarCfg, SwarCfg.expMask, AxisMasks.get, hr]
      · omega)
  exact {
    hK_ge := hK_ge
    hK_le := hK_le
    hnSlots := rfl
    hstride := rfl
    hnMon := hnMon
    htop_lt := htop.1
    htop := fun s => by rw [mkSwarCfg]; dsimp only; rw [htop.2 s, SW_HALF_eq]
    hlo_lt := hlo.1
    hlo := fun s => by rw [mkSwarCfg]; dsimp only; rw [hlo.2 s, hLo_eq]
    hkeep_lt := hkeep.1
    hkeep := fun s => by rw [mkSwarCfg]; dsimp only; rw [hkeep.2 s, hKeep_eq]
    hkeepK_lt := hkeepK.1
    hkeepK := fun s => by rw [mkSwarCfg]; dsimp only; rw [hkeepK.2 s, hKeepK_eq]
    hlim := by rw [mkSwarCfg]; dsimp only; rw [nat_sub_eq, nat_shl_eq, nat_mul_eq, one_mul]
    hones_lt := hones.1
    hones := hones.2
    hdelta := fun ax => by fin_cases ax <;> rfl
    hdiag := fun i => by fin_cases i <;> rfl
    hexp_lt := fun ax r hr => by rw [hexp_eq ax r hr]; exact (mkExpMask_spec K ax r).1
    hexp := fun ax r hr => by rw [hexp_eq ax r hr]; exact (mkExpMask_spec K ax r).2 }

/-- Precomputed `K = 2` SWAR configuration (`165` slots, `21` monomials). -/
def cfg2 : SwarCfg := mkSwarCfg 2 8 6 21

/-- Precomputed `K = 3` SWAR configuration (`772` slots, `56` monomials). -/
def cfg3 : SwarCfg := mkSwarCfg 3 10 8 56

/-- Precomputed `K = 4` SWAR configuration (`2505` slots, `126` monomials). -/
def cfg4 : SwarCfg := mkSwarCfg 4 12 9 126

lemma cfg2_valid : cfg2.Valid :=
  mkSwarCfg_valid 2 8 6 21 (by decide) (by decide) (by decide) (by decide)
    (by rw [card_valid_eq_countValid]; decide +kernel)

lemma cfg3_valid : cfg3.Valid :=
  mkSwarCfg_valid 3 10 8 56 (by decide) (by decide) (by decide) (by decide)
    (by rw [card_valid_eq_countValid]; decide +kernel)

lemma cfg4_valid : cfg4.Valid :=
  mkSwarCfg_valid 4 12 9 126 (by decide) (by decide) (by decide) (by decide)
    (by rw [card_valid_eq_countValid]; decide +kernel)

/-! ### 4. Unified SWAR Taylor Model `SwarTM` (`K = 2, 3, 4`) and Unconditional Soundness -/

/-- Packed sign-split 5-variable SWAR Taylor model with cached degree-`d` L1 upper bounds. -/
structure SwarTM where
  pos : Nat
  neg : Nat
  rad : Nat
  m0 : Nat
  m1 : Nat
  m2 : Nat
  m3 : Nat
  m4 : Nat
  ok : Bool
  deriving Repr, DecidableEq

/-- Degree-`d` L1 upper bound accessor. -/
@[inline] def SwarTM.degM (t : SwarTM) : Nat → Nat
  | 0 => t.m0
  | 1 => t.m1
  | 2 => t.m2
  | 3 => t.m3
  | 4 => t.m4
  | _ => 0

/-- Total cached L1 upper bound `m0 + m1 + m2 + m3 + m4`. -/
@[inline] def SwarTM.l1Sum (t : SwarTM) : Nat :=
  t.m0 + t.m1 + t.m2 + t.m3 + t.m4

/-- Exact L1 norm of degree-`d` slots in packed word `x`. -/
def degL1 (K x d : Nat) : Nat :=
  ∑ u ∈ Finset.range (mStride K), slot x (d * mStride K + u)

/-- Support invariant: every invalid slot is identically zero. -/
def ValidSupport (K x : Nat) : Prop :=
  ∀ s, isValidSlot K s = false → slot x s = 0

/-- Real polynomial value represented by sign-split packed words `(p, n)`. -/
noncomputable def evalPoly (K p n : Nat) (z : Fin 5 → ℝ) : ℝ :=
  ∑ s ∈ Finset.range (mNSlots K),
    (((slot p s : ℝ) - (slot n s : ℝ)) / (SCALE : ℝ)) * monVal K s z

/-- Unconditional Taylor-model membership invariant (vacuous when `t.ok = false`). -/
def SwarTM.Mem (cfg : SwarCfg) (t : SwarTM) (f : (Fin 5 → ℝ) → ℝ) : Prop :=
  t.ok = true →
    t.pos < 2 ^ (mNSlots cfg.K * SW) ∧
    t.neg < 2 ^ (mNSlots cfg.K * SW) ∧
    ValidSupport cfg.K t.pos ∧
    ValidSupport cfg.K t.neg ∧
    (∀ d ≤ cfg.K, degL1 cfg.K t.pos d + degL1 cfg.K t.neg d ≤ t.degM d) ∧
    t.l1Sum ≤ L1_CAP ∧
    ∀ z : Fin 5 → ℝ, (∀ i, |z i| ≤ 1) →
      |f z - evalPoly cfg.K t.pos t.neg z| ≤ radReal t.rad

/-! #### 4.1 Core Summing, Norm, and Shift-Rounding Lemmas -/

private lemma scale_eq_two_pow : (SCALE : ℝ) = (2 : ℝ) ^ B_SHIFT := by
  norm_num [SCALE, B_SHIFT]

private lemma scale_nat_eq_two_pow : SCALE = 2 ^ B_SHIFT := by decide

private lemma scale_pos_swar : (0 : ℝ) < (SCALE : ℝ) := by norm_num [SCALE]

private lemma sum_range_mul_nat (m str : Nat) (f : Nat → Nat) :
    ∑ s ∈ Finset.range (m * str), f s =
      ∑ d ∈ Finset.range m, ∑ u ∈ Finset.range str, f (d * str + u) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : (m + 1) * str = m * str + str := by ring
    rw [hmul, Finset.sum_range_add, Finset.sum_range_succ, ih]

private lemma sum_range_mul_real (m str : Nat) (f : Nat → ℝ) :
    ∑ s ∈ Finset.range (m * str), f s =
      ∑ d ∈ Finset.range m, ∑ u ∈ Finset.range str, f (d * str + u) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : (m + 1) * str = m * str + str := by ring
    rw [hmul, Finset.sum_range_add, Finset.sum_range_succ, ih]

lemma sum_nSlots_eq_sum_degL1 (K x : Nat) :
    ∑ s ∈ Finset.range (mNSlots K), slot x s =
      ∑ d ∈ Finset.range (K + 1), degL1 K x d :=
  sum_range_mul_nat (K + 1) (mStride K) (slot x)

lemma sum_degM_le_l1Sum {K : Nat} (hK : K ≤ 4) (t : SwarTM) :
    ∑ d ∈ Finset.range (K + 1), t.degM d ≤ t.l1Sum := by
  have h5 : ∑ d ∈ Finset.range 5, t.degM d = t.l1Sum := by
    simp [Finset.sum_range_succ, SwarTM.degM, SwarTM.l1Sum]
  rw [← h5]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))

lemma mem_l1_le {cfg : SwarCfg} (hcfg : cfg.Valid) {t : SwarTM} {f : (Fin 5 → ℝ) → ℝ}
    (ht : t.Mem cfg f) (hok : t.ok = true) :
    (∑ s ∈ Finset.range (mNSlots cfg.K), slot t.pos s) +
      (∑ s ∈ Finset.range (mNSlots cfg.K), slot t.neg s) ≤ t.l1Sum := by
  rcases ht hok with ⟨_, _, _, _, hdeg, _, _⟩
  rw [sum_nSlots_eq_sum_degL1, sum_nSlots_eq_sum_degL1, ← Finset.sum_add_distrib]
  have hle : ∑ d ∈ Finset.range (cfg.K + 1), (degL1 cfg.K t.pos d + degL1 cfg.K t.neg d) ≤
      ∑ d ∈ Finset.range (cfg.K + 1), t.degM d :=
    Finset.sum_le_sum fun d hd => hdeg d (by have := Finset.mem_range.mp hd; omega)
  exact hle.trans (sum_degM_le_l1Sum hcfg.hK_le t)

lemma evalPoly_abs_le (K p n : Nat) {z : Fin 5 → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    |evalPoly K p n z| ≤
      radReal ((∑ s ∈ Finset.range (mNSlots K), slot p s) +
        (∑ s ∈ Finset.range (mNSlots K), slot n s)) := by
  unfold evalPoly radReal
  have h1 : |∑ s ∈ Finset.range (mNSlots K),
        (((slot p s : ℝ) - (slot n s : ℝ)) / (SCALE : ℝ)) * monVal K s z| ≤
      ∑ s ∈ Finset.range (mNSlots K),
        |(((slot p s : ℝ) - (slot n s : ℝ)) / (SCALE : ℝ)) * monVal K s z| :=
    Finset.abs_sum_le_sum_abs _ _
  refine h1.trans ?_
  have h2 : ∑ s ∈ Finset.range (mNSlots K),
        |(((slot p s : ℝ) - (slot n s : ℝ)) / (SCALE : ℝ)) * monVal K s z| ≤
      ∑ s ∈ Finset.range (mNSlots K),
        ((slot p s : ℝ) + (slot n s : ℝ)) / (SCALE : ℝ) := by
    refine Finset.sum_le_sum fun s _ => ?_
    rw [abs_mul, abs_div, abs_of_pos scale_pos_swar]
    have hm := monVal_abs_le_one K s hz
    have ha : |(slot p s : ℝ) - (slot n s : ℝ)| ≤ (slot p s : ℝ) + (slot n s : ℝ) := by
      have hp0 : (0 : ℝ) ≤ (slot p s : ℝ) := Nat.cast_nonneg _
      have hn0 : (0 : ℝ) ≤ (slot n s : ℝ) := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> linarith only [hp0, hn0]
    have hdiv : |(slot p s : ℝ) - (slot n s : ℝ)| / (SCALE : ℝ) ≤
        ((slot p s : ℝ) + (slot n s : ℝ)) / (SCALE : ℝ) :=
      div_le_div_of_nonneg_right ha scale_pos_swar.le
    have hnn : 0 ≤ |(slot p s : ℝ) - (slot n s : ℝ)| / (SCALE : ℝ) := by positivity
    nlinarith only [hdiv, hm, hnn, abs_nonneg (monVal K s z)]
  refine h2.trans ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  push_cast
  exact le_rfl

lemma mem_f_abs_le {cfg : SwarCfg} (hcfg : cfg.Valid) {t : SwarTM} {f : (Fin 5 → ℝ) → ℝ}
    (ht : t.Mem cfg f) (hok : t.ok = true) {z : Fin 5 → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    |f z| ≤ radReal (t.l1Sum + t.rad) := by
  rcases ht hok with ⟨_, _, _, _, _, _, hfe⟩
  have h1 := hfe z hz
  have h2 := evalPoly_abs_le cfg.K t.pos t.neg hz
  have h3 := mem_l1_le hcfg ht hok
  have h4 : radReal ((∑ s ∈ Finset.range (mNSlots cfg.K), slot t.pos s) +
      (∑ s ∈ Finset.range (mNSlots cfg.K), slot t.neg s)) ≤ radReal t.l1Sum := by
    unfold radReal
    exact div_le_div_of_nonneg_right (by exact_mod_cast h3) scale_pos_swar.le
  rw [radReal_add]
  have htri : |f z| ≤ |f z - evalPoly cfg.K t.pos t.neg z| + |evalPoly cfg.K t.pos t.neg z| := by
    have : f z = (f z - evalPoly cfg.K t.pos t.neg z) + evalPoly cfg.K t.pos t.neg z := by ring
    conv_lhs => rw [this]
    exact abs_add_le _ _
  linarith only [htri, h1, h2, h4]

/-- Degree-`0..4` L1 norms returned by `computeDegNorms` (avoids nested tuple `match`es). -/
structure DegNorms where
  m0 : Nat
  m1 : Nat
  m2 : Nat
  m3 : Nat
  m4 : Nat

@[inline] def DegNorms.deg (dn : DegNorms) : Nat → Nat
  | 0 => dn.m0
  | 1 => dn.m1
  | 2 => dn.m2
  | 3 => dn.m3
  | 4 => dn.m4
  | _ => 0

@[inline] def DegNorms.total (dn : DegNorms) : Nat :=
  dn.m0 + dn.m1 + dn.m2 + dn.m3 + dn.m4

/-- Compute exact degree-`0..4` L1 norms in ONE horizontal `Nat.mul` by `cfg.onesDeg`. -/
@[inline] def computeDegNorms (cfg : SwarCfg) (p n : Nat) : DegNorms :=
  let hs := Nat.mul (Nat.add p n) cfg.onesDeg
  let s := cfg.strideVal
  { m0 := slot hs (s - 1)
    m1 := slot hs (2 * s - 1)
    m2 := slot hs (3 * s - 1)
    m3 := if (3 : Nat).ble cfg.K then slot hs (4 * s - 1) else 0
    m4 := if (4 : Nat).ble cfg.K then slot hs (5 * s - 1) else 0 }

lemma mStride_le_501 {K : Nat} (hK : K ≤ 4) : mStride K ≤ 501 := by
  unfold mStride
  have h1 : (K + 1) ^ 3 ≤ 5 ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : K * (K + 1) ^ 3 ≤ 4 * 5 ^ 3 := Nat.mul_le_mul hK h1
  omega

lemma computeDegNorms_spec {cfg : SwarCfg} (hcfg : cfg.Valid) {p n : Nat}
    (hp : p < 2 ^ (mNSlots cfg.K * SW)) (hn : n < 2 ^ (mNSlots cfg.K * SW))
    (hsum : ∑ s ∈ Finset.range (mNSlots cfg.K), (slot p s + slot n s) < 2 ^ 160) :
    let dn := computeDegNorms cfg p n
    (∀ d ≤ cfg.K, degL1 cfg.K p d + degL1 cfg.K n d = dn.deg d) ∧
    dn.m0 = degL1 cfg.K p 0 + degL1 cfg.K n 0 ∧
    dn.total = (∑ s ∈ Finset.range (mNSlots cfg.K), slot p s) +
      (∑ s ∈ Finset.range (mNSlots cfg.K), slot n s) := by
  have h160_lt : 2 ^ 160 < 2 ^ SW := Nat.pow_lt_pow_right Nat.one_lt_two (by decide)
  have hadd := add_lt_of_slot_add_lt hp hn (fun s hs => by
    have h1 := Finset.single_le_sum (f := fun i => slot p i + slot n i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
    omega)
  have hL1_pn : (∑ s ∈ Finset.range (mNSlots cfg.K), slot (p + n) s) * mStride cfg.K < 2 ^ SW := by
    have hsum_eq : ∑ s ∈ Finset.range (mNSlots cfg.K), slot (p + n) s =
        ∑ s ∈ Finset.range (mNSlots cfg.K), (slot p s + slot n s) :=
      Finset.sum_congr rfl fun s _ => hadd.2 s
    rw [hsum_eq]
    have hst := mStride_le_501 hcfg.hK_le
    have hpow : 2 ^ 160 * 501 < 2 ^ SW := by norm_num [SW]
    have hmul := Nat.mul_le_mul (Nat.le_of_lt hsum) hst
    omega
  have hslot_d : ∀ d, slot ((p + n) * cfg.onesDeg) ((d + 1) * mStride cfg.K - 1) =
      degL1 cfg.K p d + degL1 cfg.K n d := by
    intro d
    rw [slot_mul_onesDeg (mStride_pos cfg.K) hadd.1 hcfg.hones_lt hcfg.hones hL1_pn d]
    unfold degL1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => hadd.2 _
  have hs0 : (0 + 1) * mStride cfg.K - 1 = mStride cfg.K - 1 := by ring_nf
  have hs1 : (1 + 1) * mStride cfg.K - 1 = 2 * mStride cfg.K - 1 := by ring_nf
  have hs2 : (2 + 1) * mStride cfg.K - 1 = 3 * mStride cfg.K - 1 := by ring_nf
  have hs3 : (3 + 1) * mStride cfg.K - 1 = 4 * mStride cfg.K - 1 := by ring_nf
  have hs4 : (4 + 1) * mStride cfg.K - 1 = 5 * mStride cfg.K - 1 := by ring_nf
  have h0 : (computeDegNorms cfg p n).m0 = degL1 cfg.K p 0 + degL1 cfg.K n 0 := by
    dsimp only [computeDegNorms]; rw [nat_mul_eq, nat_add_eq, hcfg.hstride, ← hs0]; exact hslot_d 0
  have h1 : (computeDegNorms cfg p n).m1 = degL1 cfg.K p 1 + degL1 cfg.K n 1 := by
    dsimp only [computeDegNorms]; rw [nat_mul_eq, nat_add_eq, hcfg.hstride, ← hs1]; exact hslot_d 1
  have h2 : (computeDegNorms cfg p n).m2 = degL1 cfg.K p 2 + degL1 cfg.K n 2 := by
    dsimp only [computeDegNorms]; rw [nat_mul_eq, nat_add_eq, hcfg.hstride, ← hs2]; exact hslot_d 2
  have h3t : 3 ≤ cfg.K → (computeDegNorms cfg p n).m3 =
      degL1 cfg.K p 3 + degL1 cfg.K n 3 := by
    intro hk; dsimp only [computeDegNorms]
    have hb : (3 : Nat).ble cfg.K = true := Nat.ble_eq.mpr hk
    simp only [hb, ↓reduceIte, nat_mul_eq, nat_add_eq, hcfg.hstride, ← hs3]
    exact hslot_d 3
  have h4t : 4 ≤ cfg.K → (computeDegNorms cfg p n).m4 =
      degL1 cfg.K p 4 + degL1 cfg.K n 4 := by
    intro hk; dsimp only [computeDegNorms]
    have hb : (4 : Nat).ble cfg.K = true := Nat.ble_eq.mpr hk
    simp only [hb, ↓reduceIte, nat_mul_eq, nat_add_eq, hcfg.hstride, ← hs4]
    exact hslot_d 4
  have h3f : ¬ 3 ≤ cfg.K → (computeDegNorms cfg p n).m3 = 0 := by
    intro hk; dsimp only [computeDegNorms]
    have hb : (3 : Nat).ble cfg.K = false := by
      cases h : (3 : Nat).ble cfg.K
      · rfl
      · exact absurd (Nat.ble_eq.mp h) hk
    simp [hb]
  have h4f : ¬ 4 ≤ cfg.K → (computeDegNorms cfg p n).m4 = 0 := by
    intro hk; dsimp only [computeDegNorms]
    have hb : (4 : Nat).ble cfg.K = false := by
      cases h : (4 : Nat).ble cfg.K
      · rfl
      · exact absurd (Nat.ble_eq.mp h) hk
    simp [hb]
  refine ⟨fun d hd => ?_, h0, ?_⟩
  · rcases d with _ | _ | _ | _ | _ | d
    · exact h0.symm
    · exact h1.symm
    · exact h2.symm
    · exact (h3t hd).symm
    · exact (h4t hd).symm
    · have := hcfg.hK_le; omega
  · dsimp only [DegNorms.total]
    rw [sum_nSlots_eq_sum_degL1, sum_nSlots_eq_sum_degL1, ← Finset.sum_add_distrib]
    have hKcases : cfg.K = 2 ∨ cfg.K = 3 ∨ cfg.K = 4 := by
      have := hcfg.hK_ge; have := hcfg.hK_le; omega
    rcases hKcases with hK | hK | hK
    · rw [h0, h1, h2, h3f (by omega), h4f (by omega), hK]
      simp [Finset.sum_range_succ]
    · rw [h0, h1, h2, h3t (by omega), h4f (by omega), hK]
      simp [Finset.sum_range_succ]
    · rw [h0, h1, h2, h3t (by omega), h4t (by omega), hK]
      simp [Finset.sum_range_succ]

private lemma ble_bias_true (a : Nat) : BIAS.ble a = true ↔ BIAS ≤ a := by rw [Nat.ble_eq]

private lemma ble_bias_false (a : Nat) : BIAS.ble a = false ↔ a < BIAS := by
  cases h : BIAS.ble a
  · constructor
    · intro _; by_contra hge
      have ht : BIAS.ble a = true := Nat.ble_eq.mpr (Nat.le_of_not_gt hge)
      rw [ht] at h; exact absurd h (by decide)
    · intro _; rfl
  · constructor
    · intro hf; exact absurd hf (by decide)
    · intro hlt; have := Nat.ble_eq.mp h; omega

/-- Truncation error of `shiftSlotsByWith` on `(pc, nc)` with `ValidSupport`:
at most `cfg.nMon` ULPs when slot-disjoint, or `2 * cfg.nMon` ULPs in general. -/
private lemma nat_div_pow_err (a sh : Nat) :
    |(a : ℝ) / (2 : ℝ) ^ sh - ((a / 2 ^ sh : Nat) : ℝ)| ≤ 1 := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ sh := by positivity
  have hdm := Nat.div_add_mod a (2 ^ sh)
  have hlt : a % 2 ^ sh < 2 ^ sh := Nat.mod_lt a (Nat.pow_pos (by decide : 0 < 2))
  have hR1 : ((a / 2 ^ sh : Nat) : ℝ) * (2 : ℝ) ^ sh ≤ (a : ℝ) := by
    have : 2 ^ sh * (a / 2 ^ sh) ≤ a := by omega
    have hR : ((2 ^ sh : Nat) : ℝ) * ((a / 2 ^ sh : Nat) : ℝ) ≤ (a : ℝ) := by exact_mod_cast this
    push_cast at hR; linarith only [hR]
  have hR2 : (a : ℝ) ≤ (((a / 2 ^ sh : Nat) : ℝ) + 1) * (2 : ℝ) ^ sh := by
    have hlt2 : a ≤ 2 ^ sh * (a / 2 ^ sh) + 2 ^ sh := by omega
    have hR : (a : ℝ) ≤ ((2 ^ sh : Nat) : ℝ) * ((a / 2 ^ sh : Nat) : ℝ) + ((2 ^ sh : Nat) : ℝ) := by
      exact_mod_cast hlt2
    push_cast at hR; linarith only [hR]
  rw [abs_le]
  constructor
  · have : ((a / 2 ^ sh : Nat) : ℝ) ≤ (a : ℝ) / (2 : ℝ) ^ sh := (le_div_iff₀ h2pos).mpr hR1
    linarith only [this]
  · have : (a : ℝ) / (2 : ℝ) ^ sh ≤ ((a / 2 ^ sh : Nat) : ℝ) + 1 := (div_le_iff₀ h2pos).mpr hR2
    linarith only [this]

lemma evalPoly_shift_err {cfg : SwarCfg} (hcfg : cfg.Valid) {sh keepMask pc nc : Nat}
    (hsh : sh < SW)
    (hmk_lt : keepMask < 2 ^ (mNSlots cfg.K * SW))
    (hmk : ∀ s, slot keepMask s = if s < mNSlots cfg.K then 2 ^ (SW - sh) - 1 else 0)
    (hp : pc < 2 ^ (mNSlots cfg.K * SW)) (hn : nc < 2 ^ (mNSlots cfg.K * SW))
    (hvp : ValidSupport cfg.K pc) (hvn : ValidSupport cfg.K nc)
    {z : Fin 5 → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    let pOut := shiftSlotsByWith keepMask pc sh
    let nOut := shiftSlotsByWith keepMask nc sh
    ((∀ s, slot pc s = 0 ∨ slot nc s = 0) →
      |evalPoly cfg.K pc nc z / (2 : ℝ) ^ sh - evalPoly cfg.K pOut nOut z| ≤
        radReal cfg.nMon) ∧
    |evalPoly cfg.K pc nc z / (2 : ℝ) ^ sh - evalPoly cfg.K pOut nOut z| ≤
      radReal (2 * cfg.nMon) := by
  intro pOut nOut
  have hsp := shiftSlotsByWith_spec hsh hp hmk_lt hmk
  have hsn := shiftSlotsByWith_spec hsh hn hmk_lt hmk
  have hdiff_eq : evalPoly cfg.K pc nc z / (2 : ℝ) ^ sh - evalPoly cfg.K pOut nOut z =
      ∑ s ∈ (Finset.range (mNSlots cfg.K)).filter (fun s => isValidSlot cfg.K s = true),
        ((((slot pc s : ℝ) / (2 : ℝ) ^ sh - ((slot pc s / 2 ^ sh : Nat) : ℝ)) -
          ((slot nc s : ℝ) / (2 : ℝ) ^ sh - ((slot nc s / 2 ^ sh : Nat) : ℝ))) /
          (SCALE : ℝ)) * monVal cfg.K s z := by
    unfold evalPoly
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    rw [← Finset.sum_subset
      (Finset.filter_subset (fun s => isValidSlot cfg.K s = true) (Finset.range (mNSlots cfg.K)))]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [hsp.2 s, hsn.2 s]; ring
    · intro s hs hnf
      simp only [Finset.mem_filter, not_and] at hnf
      have hinv : isValidSlot cfg.K s = false := by
        cases h : isValidSlot cfg.K s
        · rfl
        · exact absurd h (hnf hs)
      rw [hsp.2 s, hsn.2 s, hvp s hinv, hvn s hinv]
      simp
  have hcard : (((Finset.range (mNSlots cfg.K)).filter
      (fun s => isValidSlot cfg.K s = true)).card : ℝ) ≤ (cfg.nMon : ℝ) := by
    exact_mod_cast hcfg.hnMon
  have hbound (C : Nat)
      (hC : ∀ s, |((slot pc s : ℝ) / (2 : ℝ) ^ sh - ((slot pc s / 2 ^ sh : Nat) : ℝ)) -
        ((slot nc s : ℝ) / (2 : ℝ) ^ sh - ((slot nc s / 2 ^ sh : Nat) : ℝ))| ≤ (C : ℝ)) :
      |evalPoly cfg.K pc nc z / (2 : ℝ) ^ sh - evalPoly cfg.K pOut nOut z| ≤
        radReal (C * cfg.nMon) := by
    rw [hdiff_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hstep : ∑ s ∈ (Finset.range (mNSlots cfg.K)).filter (fun s => isValidSlot cfg.K s = true),
        |((((slot pc s : ℝ) / (2 : ℝ) ^ sh - ((slot pc s / 2 ^ sh : Nat) : ℝ)) -
          ((slot nc s : ℝ) / (2 : ℝ) ^ sh - ((slot nc s / 2 ^ sh : Nat) : ℝ))) /
          (SCALE : ℝ)) * monVal cfg.K s z| ≤
        ∑ _s ∈ (Finset.range (mNSlots cfg.K)).filter (fun s => isValidSlot cfg.K s = true),
          (C : ℝ) / (SCALE : ℝ) := by
      refine Finset.sum_le_sum fun s _ => ?_
      rw [abs_mul, abs_div, abs_of_pos scale_pos_swar]
      have h1 := hC s
      have hm := monVal_abs_le_one cfg.K s hz
      have hdiv : |((slot pc s : ℝ) / (2 : ℝ) ^ sh - ((slot pc s / 2 ^ sh : Nat) : ℝ)) -
          ((slot nc s : ℝ) / (2 : ℝ) ^ sh - ((slot nc s / 2 ^ sh : Nat) : ℝ))| / (SCALE : ℝ) ≤
          (C : ℝ) / (SCALE : ℝ) :=
        div_le_div_of_nonneg_right h1 scale_pos_swar.le
      have hnn : 0 ≤ |((slot pc s : ℝ) / (2 : ℝ) ^ sh - ((slot pc s / 2 ^ sh : Nat) : ℝ)) -
          ((slot nc s : ℝ) / (2 : ℝ) ^ sh - ((slot nc s / 2 ^ sh : Nat) : ℝ))| / (SCALE : ℝ) := by
        positivity
      nlinarith only [hdiv, hm, hnn, abs_nonneg (monVal cfg.K s z)]
    refine hstep.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    rw [radReal, Nat.cast_mul, ← mul_div_assoc, mul_comm (C : ℝ)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg C))
      scale_pos_swar.le
  constructor
  · intro hdisj
    have h1 := hbound 1 (fun s => by
      rcases hdisj s with hp0 | hn0
      · rw [hp0]; simp only [Nat.cast_zero, zero_div, Nat.zero_div, sub_self, zero_sub, abs_neg]
        simpa using nat_div_pow_err (slot nc s) sh
      · rw [hn0]; simp only [Nat.cast_zero, zero_div, Nat.zero_div, sub_self, sub_zero]
        simpa using nat_div_pow_err (slot pc s) sh)
    simpa [one_mul] using h1
  · exact hbound 2 (fun s => by
      have hp1 := nat_div_pow_err (slot pc s) sh
      have hn1 := nat_div_pow_err (slot nc s) sh
      have htri : |((slot pc s : ℝ) / (2 : ℝ) ^ sh - ((slot pc s / 2 ^ sh : Nat) : ℝ)) -
          ((slot nc s : ℝ) / (2 : ℝ) ^ sh - ((slot nc s / 2 ^ sh : Nat) : ℝ))| ≤
          |(slot pc s : ℝ) / (2 : ℝ) ^ sh - ((slot pc s / 2 ^ sh : Nat) : ℝ)| +
          |(slot nc s : ℝ) / (2 : ℝ) ^ sh - ((slot nc s / 2 ^ sh : Nat) : ℝ)| := abs_sub _ _
      push_cast; linarith only [htri, hp1, hn1])

/-! #### 4.2 Constructors: `top`, `const`, `fromIv`, `var`, `boxCoordSWAR`, `tighten` -/

/-- Unbounded sentinel Taylor model (`ok = false`). -/
@[inline] def SwarTM.top : SwarTM := ⟨0, 0, 0, 0, 0, 0, 0, 0, false⟩

lemma SwarTM.top_sound (cfg : SwarCfg) (f : (Fin 5 → ℝ) → ℝ) : SwarTM.top.Mem cfg f := by
  intro h; simp [SwarTM.top] at h

/-- Constant SWAR Taylor model from an offset-binary `Nat` code `a`. -/
@[inline] def SwarTM.const (a : Nat) : SwarTM :=
  if inRange a then
    let v := nabs a
    if BIAS.ble a then ⟨v, 0, 0, v, 0, 0, 0, 0, true⟩
    else ⟨0, v, 0, v, 0, 0, 0, 0, true⟩
  else SwarTM.top

private lemma single_slot_lt {n s v : Nat} (hs : s < n) (hv : v < 2 ^ SW) :
    v * 2 ^ (s * SW) < 2 ^ (n * SW) ∧
    ∀ t, slot (v * 2 ^ (s * SW)) t = if t = s then v else 0 := by
  have h1 : v * 2 ^ (s * SW) < 2 ^ SW * 2 ^ (s * SW) :=
    Nat.mul_lt_mul_of_pos_right hv (by positivity)
  have h2 : 2 ^ SW * 2 ^ (s * SW) = 2 ^ ((s + 1) * SW) := by
    rw [← pow_add]; congr 1; ring
  have h3 : 2 ^ ((s + 1) * SW) ≤ 2 ^ (n * SW) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right SW hs)
  refine ⟨by omega, fun t => ?_⟩
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_slot, Nat.testBit_mul_two_pow]
  by_cases hts : t = s
  · subst hts
    simp only [↓reduceIte]
    by_cases hj : j < SW
    · simp [hj]
    · have hf : v.testBit j = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hv
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hj)))
      simp [hj, hf]
  · simp only [hts, ↓reduceIte, Nat.zero_testBit]
    by_cases hj : j < SW
    · by_cases hge : s * SW ≤ t * SW + j
      · have hgt : SW ≤ t * SW + j - s * SW := by
          rcases Nat.lt_or_gt_of_ne (Ne.symm hts) with hst | hts'
          · have : (s + 1) * SW ≤ t * SW := Nat.mul_le_mul_right SW hst
            have : (s + 1) * SW = s * SW + SW := by ring
            omega
          · have : (t + 1) * SW ≤ s * SW := Nat.mul_le_mul_right SW hts'
            have : (t + 1) * SW = t * SW + SW := by ring
            omega
        have hf : v.testBit (t * SW + j - s * SW) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) hgt))
        simp [hj, hge, hf]
      · simp [hj, hge]
    · simp [hj]

lemma SwarTM.const_sound {cfg : SwarCfg} (hcfg : cfg.Valid) (a : Nat) :
    (SwarTM.const a).Mem cfg (fun _ => toReal a) := by
  intro hok
  unfold SwarTM.const at hok ⊢
  by_cases hir : inRange a = true
  · simp only [hir, ↓reduceIte] at hok ⊢
    have hda : nabs a ≤ MAX_V := nabs_le_of_inRange hir
    have hv_lt : nabs a < 2 ^ SW := lt_of_le_of_lt hda (by norm_num [MAX_V, SW])
    have hv_cap : nabs a ≤ L1_CAP := le_trans hda (by norm_num [MAX_V, L1_CAP])
    have h0_lt : 0 < mNSlots cfg.K := valid_slot_lt_nSlots (valid_zero cfg.K)
    have hss := single_slot_lt (n := mNSlots cfg.K) (s := 0) (v := nabs a) h0_lt hv_lt
    simp only [zero_mul, pow_zero, mul_one] at hss
    have hsupp : ValidSupport cfg.K (nabs a) := fun s hs => by
      rw [hss.2 s]
      have hne : s ≠ 0 := by intro h0; subst h0; simp [valid_zero] at hs
      simp [hne]
    have hdeg_v : ∀ d, degL1 cfg.K (nabs a) d = if d = 0 then nabs a else 0 := by
      intro d; unfold degL1
      by_cases hd0 : d = 0
      · subst hd0
        rw [Finset.sum_eq_single 0]
        · simp [hss.2 0]
        · intro u _ hu0; simp [hss.2 u, hu0]
        · intro h0; exact absurd (Finset.mem_range.mpr (mStride_pos cfg.K)) h0
      · rw [if_neg hd0]
        refine Finset.sum_eq_zero fun u _ => ?_
        have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
        have hne : d * mStride cfg.K + u ≠ 0 :=
          (Nat.add_pos_left (Nat.mul_pos hd_pos (mStride_pos cfg.K)) u).ne'
        rw [hss.2, if_neg hne]
    have hdeg_0 : ∀ d, degL1 cfg.K 0 d = 0 := fun d => by
      unfold degL1; exact Finset.sum_eq_zero fun _ _ => slot_zero _
    by_cases hge : BIAS ≤ a
    · have hb : BIAS.ble a = true := (ble_bias_true a).mpr hge
      simp only [hb, ↓reduceIte]
      refine ⟨hss.1, by positivity, hsupp, fun _ _ => slot_zero _, fun d _ => ?_,
        by simp [SwarTM.l1Sum]; omega, fun z _ => ?_⟩
      · rw [hdeg_v d, hdeg_0 d]; rcases d with _ | d <;> simp [SwarTM.degM]
      · have heval : evalPoly cfg.K (nabs a) 0 z = radReal (nabs a) := by
          unfold evalPoly
          rw [Finset.sum_eq_single 0]
          · rw [hss.2 0, slot_zero, monVal_zero]; simp [radReal]
          · intro s _ hs0; rw [hss.2 s, slot_zero]; simp [hs0]
          · intro h0; exact absurd (Finset.mem_range.mpr h0_lt) h0
        rw [heval, (toReal_eq_sign_nabs a).1 hge, sub_self, abs_zero, radReal_zero]
    · have hlt : a < BIAS := Nat.lt_of_not_ge hge
      have hb : BIAS.ble a = false := (ble_bias_false a).mpr hlt
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by positivity, hss.1, fun _ _ => slot_zero _, hsupp, fun d _ => ?_,
        by simp [SwarTM.l1Sum]; omega, fun z _ => ?_⟩
      · rw [hdeg_0 d, hdeg_v d]; rcases d with _ | d <;> simp [SwarTM.degM]
      · have heval : evalPoly cfg.K 0 (nabs a) z = -radReal (nabs a) := by
          unfold evalPoly
          rw [Finset.sum_eq_single 0]
          · rw [hss.2 0, slot_zero, monVal_zero]; simp [radReal, neg_div]
          · intro s _ hs0; rw [hss.2 s, slot_zero]; simp [hs0]
          · intro h0; exact absurd (Finset.mem_range.mpr h0_lt) h0
        rw [heval, (toReal_eq_sign_nabs a).2 hlt, sub_self, abs_zero, radReal_zero]
  · simp [hir, SwarTM.top] at hok

/-- Constant SWAR Taylor model enclosing a verified interval `I : MIv`. -/
@[inline] def SwarTM.fromIv (I : MIv) : SwarTM :=
  if I.ok then
    let mr := I.midRad
    let c := SwarTM.const mr.1
    if c.ok then { c with rad := mr.2 } else SwarTM.top
  else SwarTM.top

lemma SwarTM.fromIv_sound {cfg : SwarCfg} (hcfg : cfg.Valid) {I : MIv} {x : ℝ} (hI : I.Mem x) :
    (SwarTM.fromIv I).Mem cfg (fun _ => x) := by
  intro hok
  unfold SwarTM.fromIv at hok ⊢
  by_cases h1 : I.ok = true
  · simp only [h1, ↓reduceIte] at hok ⊢
    by_cases h2 : (SwarTM.const I.midRad.1).ok = true
    · simp only [h2, ↓reduceIte] at hok ⊢
      have ⟨_, hmr⟩ := MIv.midRad_sound hI h1
      rcases SwarTM.const_sound hcfg I.midRad.1 h2 with ⟨h1', h2', h3', h4', h5', h6', h7'⟩
      refine ⟨h1', h2', h3', h4', h5', h6', fun z hz => ?_⟩
      have h0 := h7' z hz
      rw [radReal_zero, abs_le] at h0
      have heq : toReal I.midRad.1 = evalPoly cfg.K (SwarTM.const I.midRad.1).pos
          (SwarTM.const I.midRad.1).neg z := by linarith only [h0.1, h0.2]
      rw [← heq]; exact hmr
    · simp [h2, SwarTM.top] at hok
  · simp [h1, SwarTM.top] at hok

/-- Affine coordinate SWAR Taylor model `mid + hw * z_i` (`mid, hw` offset-binary). -/
@[inline] def SwarTM.var (cfg : SwarCfg) (i : Fin 5) (mid hw : Nat) : SwarTM :=
  if inRange mid && inRange hw then
    let vm := nabs mid
    let vh := nabs hw
    let sh := Nat.mul (cfg.delta i) SW
    let pm := if BIAS.ble mid then vm else 0
    let nm := if BIAS.ble mid then 0 else vm
    let ph := if BIAS.ble hw then Nat.shiftLeft vh sh else 0
    let nh := if BIAS.ble hw then 0 else Nat.shiftLeft vh sh
    ⟨Nat.add pm ph, Nat.add nm nh, 0, vm, vh, 0, 0, 0, true⟩
  else SwarTM.top

lemma SwarTM.var_sound {cfg : SwarCfg} (hcfg : cfg.Valid) (i : Fin 5) (mid hw : Nat) :
    (SwarTM.var cfg i mid hw).Mem cfg (fun z => toReal mid + toReal hw * z i) := by
  intro hok
  unfold SwarTM.var at hok ⊢
  by_cases hir : (inRange mid && inRange hw) = true
  · simp only [hir, ↓reduceIte] at hok ⊢
    simp only [Bool.and_eq_true] at hir
    have hdm := nabs_le_of_inRange hir.1
    have hdh := nabs_le_of_inRange hir.2
    have hvm_lt : nabs mid < 2 ^ SW := lt_of_le_of_lt hdm (by norm_num [MAX_V, SW])
    have hvh_lt : nabs hw < 2 ^ SW := lt_of_le_of_lt hdh (by norm_num [MAX_V, SW])
    have hcap : nabs mid + nabs hw ≤ L1_CAP := by
      have : 2 * MAX_V ≤ L1_CAP := by norm_num [MAX_V, L1_CAP]
      omega
    have h0_lt : 0 < mNSlots cfg.K := valid_slot_lt_nSlots (valid_zero cfg.K)
    have hdel := valid_delta (K := cfg.K) (by have := hcfg.hK_ge; omega) i
    have hdel_ne : mDelta cfg.K i ≠ 0 := by
      have hd1 := hdel.2.2.1; intro h0; rw [h0] at hd1; simp [slotDeg] at hd1
    have hss0 := single_slot_lt (n := mNSlots cfg.K) (s := 0) (v := nabs mid) h0_lt hvm_lt
    simp only [zero_mul, pow_zero, mul_one] at hss0
    have hss1 := single_slot_lt (n := mNSlots cfg.K) (s := mDelta cfg.K i) (v := nabs hw)
      hdel.1 hvh_lt
    rw [hcfg.hdelta i]
    set pm := if BIAS.ble mid then nabs mid else 0
    set nm := if BIAS.ble mid then 0 else nabs mid
    set ph := if BIAS.ble hw then Nat.shiftLeft (nabs hw) (Nat.mul (mDelta cfg.K i) SW) else 0
    set nh := if BIAS.ble hw then 0 else Nat.shiftLeft (nabs hw) (Nat.mul (mDelta cfg.K i) SW)
    have hsh_eq : Nat.shiftLeft (nabs hw) (Nat.mul (mDelta cfg.K i) SW) =
        nabs hw * 2 ^ (mDelta cfg.K i * SW) := by rw [nat_shl_eq, nat_mul_eq]
    have hpm_lt : pm < 2 ^ (mNSlots cfg.K * SW) := by
      dsimp only [pm]; split_ifs; exact hss0.1; positivity
    have hnm_lt : nm < 2 ^ (mNSlots cfg.K * SW) := by
      dsimp only [nm]; split_ifs; positivity; exact hss0.1
    have hph_lt : ph < 2 ^ (mNSlots cfg.K * SW) := by
      dsimp only [ph]; split_ifs; rw [hsh_eq]; exact hss1.1; positivity
    have hnh_lt : nh < 2 ^ (mNSlots cfg.K * SW) := by
      dsimp only [nh]; split_ifs; positivity; rw [hsh_eq]; exact hss1.1
    have hpm_s : ∀ s, slot pm s = if s = 0 then (if BIAS.ble mid then nabs mid else 0) else 0 := by
      intro s; dsimp only [pm]; by_cases hb : BIAS.ble mid = true <;> simp [hb, hss0.2 s, slot_zero]
    have hnm_s : ∀ s, slot nm s = if s = 0 then (if BIAS.ble mid then 0 else nabs mid) else 0 := by
      intro s; dsimp only [nm]; by_cases hb : BIAS.ble mid = true <;> simp [hb, hss0.2 s, slot_zero]
    have hph_s : ∀ s, slot ph s =
        if s = mDelta cfg.K i then (if BIAS.ble hw then nabs hw else 0) else 0 := by
      intro s; dsimp only [ph]
      by_cases hb : BIAS.ble hw = true
      · simp only [hb, ↓reduceIte, hsh_eq, hss1.2 s]
      · simp [hb, slot_zero]
    have hnh_s : ∀ s, slot nh s =
        if s = mDelta cfg.K i then (if BIAS.ble hw then 0 else nabs hw) else 0 := by
      intro s; dsimp only [nh]
      by_cases hb : BIAS.ble hw = true
      · simp [hb, slot_zero]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, hsh_eq, hss1.2 s]
    have hp_add := add_lt_of_slot_add_lt hpm_lt hph_lt (fun s _ => by
      rw [hpm_s s, hph_s s]
      by_cases h0 : s = 0
      · subst h0; simp [hdel_ne.symm]; split_ifs <;> omega
      · by_cases h1 : s = mDelta cfg.K i
        · subst h1; simp [hdel_ne]; split_ifs <;> omega
        · simp [h0, h1])
    have hn_add := add_lt_of_slot_add_lt hnm_lt hnh_lt (fun s _ => by
      rw [hnm_s s, hnh_s s]
      by_cases h0 : s = 0
      · subst h0; simp [hdel_ne.symm]; split_ifs <;> omega
      · by_cases h1 : s = mDelta cfg.K i
        · subst h1; simp [hdel_ne]; split_ifs <;> omega
        · simp [h0, h1])
    have hsupp_p : ValidSupport cfg.K (pm + ph) := fun s hs => by
      rw [hp_add.2 s, hpm_s s, hph_s s]
      have h0 : s ≠ 0 := by intro h; subst h; simp [valid_zero] at hs
      have h1 : s ≠ mDelta cfg.K i := by intro h; subst h; simp [hdel.2.1] at hs
      simp [h0, h1]
    have hsupp_n : ValidSupport cfg.K (nm + nh) := fun s hs => by
      rw [hn_add.2 s, hnm_s s, hnh_s s]
      have h0 : s ≠ 0 := by intro h; subst h; simp [valid_zero] at hs
      have h1 : s ≠ mDelta cfg.K i := by intro h; subst h; simp [hdel.2.1] at hs
      simp [h0, h1]
    have hslot_sum : ∀ s, slot (pm + ph) s + slot (nm + nh) s =
        (if s = 0 then nabs mid else 0) + (if s = mDelta cfg.K i then nabs hw else 0) := by
      intro s
      rw [hp_add.2 s, hn_add.2 s, hpm_s s, hph_s s, hnm_s s, hnh_s s]
      by_cases h0 : s = 0
      · subst h0; simp only [↓reduceIte, hdel_ne.symm]; split_ifs <;> omega
      · by_cases h1 : s = mDelta cfg.K i
        · subst h1; simp only [hdel_ne, ↓reduceIte]; split_ifs <;> omega
        · simp [h0, h1]
    have hdel_pos : mDelta cfg.K i = 1 * mStride cfg.K + mDelta cfg.K i % mStride cfg.K := by
      have hdm := (Nat.div_add_mod (mDelta cfg.K i) (mStride cfg.K)).symm
      have hd1 : mDelta cfg.K i / mStride cfg.K = 1 := hdel.2.2.1
      rw [hd1, mul_one] at hdm; rw [one_mul]; exact hdm
    have hdel_mod_lt : mDelta cfg.K i % mStride cfg.K < mStride cfg.K :=
      Nat.mod_lt _ (mStride_pos cfg.K)
    simp only [nat_add_eq]
    refine ⟨hp_add.1, hn_add.1, hsupp_p, hsupp_n, fun d _ => ?_,
      by simp [SwarTM.l1Sum]; omega, fun z _ => ?_⟩
    · unfold degL1
      rw [← Finset.sum_add_distrib]
      have hrew : ∑ u ∈ Finset.range (mStride cfg.K),
          (slot (pm + ph) (d * mStride cfg.K + u) + slot (nm + nh) (d * mStride cfg.K + u)) =
          ∑ u ∈ Finset.range (mStride cfg.K),
            ((if d * mStride cfg.K + u = 0 then nabs mid else 0) +
             (if d * mStride cfg.K + u = mDelta cfg.K i then nabs hw else 0)) :=
        Finset.sum_congr rfl fun u _ => hslot_sum _
      rw [hrew, Finset.sum_add_distrib]
      rcases d with _ | _ | d
      · have hsA : ∑ u ∈ Finset.range (mStride cfg.K),
            (if 0 * mStride cfg.K + u = 0 then nabs mid else 0) = nabs mid := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro u _ hu0; simp [hu0]
          · intro h; exact absurd (Finset.mem_range.mpr (mStride_pos cfg.K)) h
        have hsB : ∑ u ∈ Finset.range (mStride cfg.K),
            (if 0 * mStride cfg.K + u = mDelta cfg.K i then nabs hw else 0) = 0 :=
          Finset.sum_eq_zero fun u hu => by
            have hu' := Finset.mem_range.mp hu
            have hne : 0 * mStride cfg.K + u ≠ mDelta cfg.K i := by omega
            simp [hne]
        rw [hsA, hsB]; simp [SwarTM.degM]
      · have hsA : ∑ u ∈ Finset.range (mStride cfg.K),
            (if 1 * mStride cfg.K + u = 0 then nabs mid else 0) = 0 :=
          Finset.sum_eq_zero fun u _ => by
            have := mStride_pos cfg.K; simp [show 1 * mStride cfg.K + u ≠ 0 by omega]
        have hsB : ∑ u ∈ Finset.range (mStride cfg.K),
            (if 1 * mStride cfg.K + u = mDelta cfg.K i then nabs hw else 0) = nabs hw := by
          rw [Finset.sum_eq_single (mDelta cfg.K i % mStride cfg.K)]
          · simp [← hdel_pos]
          · intro u _ hne; simp [show 1 * mStride cfg.K + u ≠ mDelta cfg.K i by omega]
          · intro h; exact absurd (Finset.mem_range.mpr hdel_mod_lt) h
        rw [hsA, hsB]; simp [SwarTM.degM]
      · have hsA : ∑ u ∈ Finset.range (mStride cfg.K),
            (if (d + 2) * mStride cfg.K + u = 0 then nabs mid else 0) = 0 :=
          Finset.sum_eq_zero fun u _ => by
            have := mStride_pos cfg.K
            have hgt : 0 < (d + 2) * mStride cfg.K + u := by nlinarith
            simp [Nat.ne_of_gt hgt]
        have hsB : ∑ u ∈ Finset.range (mStride cfg.K),
            (if (d + 2) * mStride cfg.K + u = mDelta cfg.K i then nabs hw else 0) = 0 :=
          Finset.sum_eq_zero fun u _ => by
            have hlt : mDelta cfg.K i < 2 * mStride cfg.K := by omega
            have hge : 2 * mStride cfg.K ≤ (d + 2) * mStride cfg.K :=
              Nat.mul_le_mul_right _ (by omega)
            simp [show (d + 2) * mStride cfg.K + u ≠ mDelta cfg.K i by omega]
        rw [hsA, hsB]; simp
    · have hreal_m : (((slot (pm + ph) 0 : ℝ) - (slot (nm + nh) 0 : ℝ)) / (SCALE : ℝ)) =
          toReal mid := by
        rw [hp_add.2 0, hn_add.2 0, hpm_s 0, hph_s 0, hnm_s 0, hnh_s 0]
        simp only [↓reduceIte, hdel_ne.symm, add_zero]
        by_cases hge : BIAS ≤ mid
        · have hb : BIAS.ble mid = true := (ble_bias_true mid).mpr hge
          simp only [hb, ↓reduceIte, Nat.cast_zero, sub_zero]
          rw [(toReal_eq_sign_nabs mid).1 hge]; rfl
        · have hlt : mid < BIAS := Nat.lt_of_not_ge hge
          have hb : BIAS.ble mid = false := (ble_bias_false mid).mpr hlt
          simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_sub]
          rw [(toReal_eq_sign_nabs mid).2 hlt, neg_div]; rfl
      have hreal_h : (((slot (pm + ph) (mDelta cfg.K i) : ℝ) -
          (slot (nm + nh) (mDelta cfg.K i) : ℝ)) / (SCALE : ℝ)) = toReal hw := by
        rw [hp_add.2 _, hn_add.2 _, hpm_s _, hph_s _, hnm_s _, hnh_s _]
        simp only [hdel_ne, ↓reduceIte, zero_add]
        by_cases hge : BIAS ≤ hw
        · have hb : BIAS.ble hw = true := (ble_bias_true hw).mpr hge
          simp only [hb, ↓reduceIte, Nat.cast_zero, sub_zero]
          rw [(toReal_eq_sign_nabs hw).1 hge]; rfl
        · have hlt : hw < BIAS := Nat.lt_of_not_ge hge
          have hb : BIAS.ble hw = false := (ble_bias_false hw).mpr hlt
          simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_sub]
          rw [(toReal_eq_sign_nabs hw).2 hlt, neg_div]; rfl
      have heval : evalPoly cfg.K (pm + ph) (nm + nh) z = toReal mid + toReal hw * z i := by
        unfold evalPoly
        have hpair : ({0, mDelta cfg.K i} : Finset Nat) ⊆ Finset.range (mNSlots cfg.K) := by
          intro s hs
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl
          · exact Finset.mem_range.mpr h0_lt
          · exact Finset.mem_range.mpr hdel.1
        rw [← Finset.sum_subset hpair]
        · rw [Finset.sum_pair hdel_ne.symm, hreal_m, hreal_h, monVal_zero, hdel.2.2.2 z, mul_one]
        · intro s _ hs
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
          rw [hp_add.2 s, hn_add.2 s, hpm_s s, hph_s s, hnm_s s, hnh_s s]
          simp [hs.1, hs.2]
      rw [heval, sub_self, abs_zero, radReal_zero]
  · simp [hir, SwarTM.top] at hok

/-- Coordinate SWAR Taylor model enclosing `z ↦ (B.affineMap z) i` (`B.lo i + B.hi i` even). -/
@[inline] def boxCoordSWAR (cfg : SwarCfg) (B : Box5) (i : Fin 5) : SwarTM :=
  let lo := B.lo i
  let hi := B.hi i
  if lo.ble hi && ((lo + hi) % 2).beq 0 then
    SwarTM.var cfg i ((lo + hi) >>> 1) (BIAS + ((hi - lo) >>> 1))
  else SwarTM.top

private lemma box_even_mid_hw_swar {lo hi : Nat} (hle : lo ≤ hi) (heven : (lo + hi) % 2 = 0) :
    toReal ((lo + hi) >>> 1) = (toReal lo + toReal hi) / 2 ∧
    toReal (BIAS + ((hi - lo) >>> 1)) = (toReal hi - toReal lo) / 2 := by
  have hm : (lo + hi) >>> 1 = (lo + hi) / 2 := Nat.shiftRight_eq_div_pow _ 1
  have hh : (hi - lo) >>> 1 = (hi - lo) / 2 := Nat.shiftRight_eq_div_pow _ 1
  rw [hm, hh]
  have h2m : 2 * ((lo + hi) / 2) = lo + hi := by omega
  have h2h : 2 * ((hi - lo) / 2) = hi - lo := by omega
  have hR1 : (2 : ℝ) * (((lo + hi) / 2 : ℕ) : ℝ) = (lo : ℝ) + (hi : ℝ) := by exact_mod_cast h2m
  have hR2 : (2 : ℝ) * (((hi - lo) / 2 : ℕ) : ℝ) = (hi : ℝ) - (lo : ℝ) := by
    have hnat : 2 * ((hi - lo) / 2) + lo = hi := by omega
    have hR : (2 : ℝ) * (((hi - lo) / 2 : ℕ) : ℝ) + (lo : ℝ) = (hi : ℝ) := by exact_mod_cast hnat
    linarith only [hR]
  have hne : (SCALE : ℝ) ≠ 0 := scale_pos_swar.ne'
  constructor
  · unfold toReal; field_simp [hne]; linarith only [hR1]
  · rw [toReal_bias_add]; unfold radReal toReal; field_simp [hne]; linarith only [hR2]

lemma boxCoordSWAR_sound {cfg : SwarCfg} (hcfg : cfg.Valid) (B : Box5) (i : Fin 5) :
    (boxCoordSWAR cfg B i).Mem cfg (fun z => B.affineMap z i) := by
  intro hok
  unfold boxCoordSWAR at hok ⊢
  by_cases h1 : ((B.lo i).ble (B.hi i) && ((B.lo i + B.hi i) % 2).beq 0) = true
  · simp only [h1, ↓reduceIte] at hok ⊢
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h1
    have ⟨hm, hh⟩ := box_even_mid_hw_swar h1.1 h1.2
    have hv := SwarTM.var_sound hcfg i ((B.lo i + B.hi i) >>> 1)
      (BIAS + ((B.hi i - B.lo i) >>> 1)) hok
    refine ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, fun z hz => ?_⟩
    unfold Box5.affineMap
    rw [← hm, ← hh]
    exact hv.2.2.2.2.2.2 z hz
  · simp [h1, SwarTM.top] at hok

/-- Re-tighten cached degree L1 norms `m0..m4` using ONE exact horizontal `onesDeg` mul. -/
@[inline] def SwarTM.tighten (cfg : SwarCfg) (t : SwarTM) : SwarTM :=
  if t.ok then
    let dn := computeDegNorms cfg t.pos t.neg
    if dn.total.ble L1_CAP then
      ⟨t.pos, t.neg, t.rad, dn.m0, dn.m1, dn.m2, dn.m3, dn.m4, true⟩
    else SwarTM.top
  else SwarTM.top

lemma SwarTM.tighten_sound {cfg : SwarCfg} (hcfg : cfg.Valid) {t : SwarTM} {f : (Fin 5 → ℝ) → ℝ}
    (ht : t.Mem cfg f) : (t.tighten cfg).Mem cfg f := by
  intro hok
  unfold SwarTM.tighten at hok ⊢
  by_cases h1 : t.ok = true
  · simp only [h1, ↓reduceIte] at hok ⊢
    rcases ht h1 with ⟨hp, hn, hvp, hvn, _, hcap, hfe⟩
    have hL1 := mem_l1_le hcfg ht h1
    have hsum160 : ∑ s ∈ Finset.range (mNSlots cfg.K), (slot t.pos s + slot t.neg s) < 2 ^ 160 := by
      rw [Finset.sum_add_distrib]
      have : L1_CAP < 2 ^ 160 := by norm_num [L1_CAP]
      omega
    have hdn := computeDegNorms_spec hcfg hp hn hsum160
    set dn := computeDegNorms cfg t.pos t.neg
    by_cases h2 : dn.total.ble L1_CAP = true
    · simp only [h2, ↓reduceIte] at hok ⊢
      refine ⟨hp, hn, hvp, hvn, fun d hd => ?_, Nat.ble_eq.mp h2, hfe⟩
      have heq := hdn.1 d hd
      rcases d with _ | _ | _ | _ | _ | d
      · exact le_of_eq heq
      · exact le_of_eq heq
      · exact le_of_eq heq
      · exact le_of_eq heq
      · exact le_of_eq heq
      · have := hcfg.hK_le; omega
    · simp [h2, SwarTM.top] at hok
  · simp [h1, SwarTM.top] at hok

/-! #### 4.3 Tight Interval Enclosure `bound` (Exact Horizontal L1 + Diagonal `z_i² ∈ [0, 1]`) -/

/-- Exact interval enclosure of `SwarTM` over `[-1, 1]^5` exploiting `z_i^2 ∈ [0, 1]` on the 5
quadratic diagonal slots and exact horizontal L1 norms (zero cancellation bloat). -/
def SwarTM.bound (cfg : SwarCfg) (t : SwarTM) : MIv :=
  if t.ok then
    let c0p := slot t.pos 0
    let c0n := slot t.neg 0
    let dn := computeDegNorms cfg t.pos t.neg
    let qp0 := slot t.pos cfg.diag0; let qn0 := slot t.neg cfg.diag0
    let qp1 := slot t.pos cfg.diag1; let qn1 := slot t.neg cfg.diag1
    let qp2 := slot t.pos cfg.diag2; let qn2 := slot t.neg cfg.diag2
    let qp3 := slot t.pos cfg.diag3; let qn3 := slot t.neg cfg.diag3
    let qp4 := slot t.pos cfg.diag4; let qn4 := slot t.neg cfg.diag4
    let qpSum := qp0 + qp1 + qp2 + qp3 + qp4
    let qnSum := qn0 + qn1 + qn2 + qn3 + qn4
    let nonConst := dn.m1 + dn.m2 + dn.m3 + dn.m4
    let other := nonConst - (qpSum + qnSum)
    let negTot := c0n + qnSum + other + t.rad
    let posTot := c0p + qpSum + other + t.rad
    if (qpSum + qnSum).ble nonConst && negTot.ble (BIAS + c0p) && c0n.ble (BIAS + posTot) then
      MIv.mkChecked (BIAS + c0p - negTot) (BIAS + posTot - c0n) true
    else MIv.top
  else MIv.top

/-- Strictly positive check `0 < f(z)` on `[-1, 1]^5`. -/
@[inline] def SwarTM.isPos (cfg : SwarCfg) (t : SwarTM) : Bool := (t.bound cfg).isPos

/-- Nonnegative check `0 ≤ f(z)` on `[-1, 1]^5`. -/
@[inline] def SwarTM.isNonneg (cfg : SwarCfg) (t : SwarTM) : Bool := (t.bound cfg).isNonneg

lemma SwarTM.bound_sound {cfg : SwarCfg} (hcfg : cfg.Valid) {t : SwarTM} {f : (Fin 5 → ℝ) → ℝ}
    (ht : t.Mem cfg f) {z : Fin 5 → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    (t.bound cfg).Mem (f z) := by
  intro hok
  unfold SwarTM.bound at hok ⊢
  by_cases h1 : t.ok = true
  · simp only [h1, ↓reduceIte] at hok ⊢
    rcases ht h1 with ⟨hp, hn, hvp, hvn, _, hcap, hfe⟩
    have hL1 := mem_l1_le hcfg ht h1
    have hsum160 : ∑ s ∈ Finset.range (mNSlots cfg.K), (slot t.pos s + slot t.neg s) < 2 ^ 160 := by
      rw [Finset.sum_add_distrib]
      have : L1_CAP < 2 ^ 160 := by norm_num [L1_CAP]
      omega
    have hdn := computeDegNorms_spec hcfg hp hn hsum160
    set dn := computeDegNorms cfg t.pos t.neg
    set c0p := slot t.pos 0
    set c0n := slot t.neg 0
    set qpSum := slot t.pos cfg.diag0 + slot t.pos cfg.diag1 + slot t.pos cfg.diag2 +
      slot t.pos cfg.diag3 + slot t.pos cfg.diag4
    set qnSum := slot t.neg cfg.diag0 + slot t.neg cfg.diag1 + slot t.neg cfg.diag2 +
      slot t.neg cfg.diag3 + slot t.neg cfg.diag4
    set nonConst := dn.m1 + dn.m2 + dn.m3 + dn.m4
    set other := nonConst - (qpSum + qnSum)
    set negTot := c0n + qnSum + other + t.rad
    set posTot := c0p + qpSum + other + t.rad
    by_cases hchk :
        ((qpSum + qnSum).ble nonConst && negTot.ble (BIAS + c0p) && c0n.ble (BIAS + posTot)) = true
    · simp only [hchk, ↓reduceIte] at hok ⊢
      simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
      simp only [MIv.mkChecked, Bool.true_and, Bool.and_eq_true] at hok ⊢
      let diagSet : Finset Nat := Finset.univ.image (mDiag cfg.K)
      have h0_not_diag : 0 ∉ diagSet := by
        simp only [diagSet, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro i h0
        have hd2 := (valid_diag hcfg.hK_ge i).2.2.1
        rw [← h0] at hd2; simp [slotDeg] at hd2
      let specSet : Finset Nat := insert 0 diagSet
      have hspec_sub : specSet ⊆ Finset.range (mNSlots cfg.K) := by
        intro s hs
        simp only [specSet, diagSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
          true_and] at hs
        rcases hs with rfl | ⟨i, rfl⟩
        · exact Finset.mem_range.mpr (valid_slot_lt_nSlots (valid_zero cfg.K))
        · exact Finset.mem_range.mpr (valid_diag hcfg.hK_ge i).1
      have hsum_diag_nat (g : Nat → Nat) :
          ∑ s ∈ diagSet, g s =
            g cfg.diag0 + g cfg.diag1 + g cfg.diag2 + g cfg.diag3 + g cfg.diag4 := by
        dsimp only [diagSet]
        rw [Finset.sum_image (fun i _ j _ hij => mDiag_injective hcfg.hK_ge hij)]
        rw [Fin.sum_univ_five]
        have h0 := hcfg.hdiag 0; have h1' := hcfg.hdiag 1; have h2' := hcfg.hdiag 2
        have h3' := hcfg.hdiag 3; have h4' := hcfg.hdiag 4
        simp only [SwarCfg.diag] at h0 h1' h2' h3' h4'
        rw [← h0, ← h1', ← h2', ← h3', ← h4']
      have hr0_eq : dn.m0 = c0p + c0n := by
        rw [hdn.2.1]
        have hdeg0 (x : Nat) (hvx : ValidSupport cfg.K x) : degL1 cfg.K x 0 = slot x 0 := by
          unfold degL1
          rw [Finset.sum_eq_single 0]
          · simp
          · intro u hu hu0
            have hinv : isValidSlot cfg.K u = false := by
              cases hv : isValidSlot cfg.K u
              · rfl
              · have hd0 : slotDeg cfg.K u = 0 := Nat.div_eq_of_lt (Finset.mem_range.mp hu)
                exact absurd (valid_deg0_eq_zero hv hd0) hu0
            simp [hvx u hinv]
          · intro h0; exact absurd (Finset.mem_range.mpr (mStride_pos cfg.K)) h0
        rw [hdeg0 t.pos hvp, hdeg0 t.neg hvn]
      have hother_eq :
          ∑ s ∈ Finset.range (mNSlots cfg.K) \ specSet, (slot t.pos s + slot t.neg s) = other := by
        have hsp := Finset.sum_sdiff hspec_sub (f := fun s => slot t.pos s + slot t.neg s)
        have hspec_val : ∑ s ∈ specSet, (slot t.pos s + slot t.neg s) =
            (c0p + c0n) + (qpSum + qnSum) := by
          dsimp only [specSet]
          rw [Finset.sum_insert h0_not_diag, Finset.sum_add_distrib,
            hsum_diag_nat (slot t.pos), hsum_diag_nat (slot t.neg)]
          dsimp only [c0p, c0n, qpSum, qnSum]; ring
        have htot_val : ∑ s ∈ Finset.range (mNSlots cfg.K), (slot t.pos s + slot t.neg s) =
            (c0p + c0n) + nonConst := by
          rw [Finset.sum_add_distrib, ← hdn.2.2]
          dsimp only [DegNorms.total, nonConst]; rw [hr0_eq]; ring
        rw [hspec_val, htot_val] at hsp
        dsimp only [other]; omega
      set term : Nat → ℝ := fun s =>
        (((slot t.pos s : ℝ) - (slot t.neg s : ℝ)) / (SCALE : ℝ)) * monVal cfg.K s z
      have heval_split : evalPoly cfg.K t.pos t.neg z =
          ((c0p : ℝ) - (c0n : ℝ)) / (SCALE : ℝ) +
          (∑ s ∈ diagSet, term s) +
          (∑ s ∈ Finset.range (mNSlots cfg.K) \ specSet, term s) := by
        have hsp := (Finset.sum_sdiff hspec_sub (f := term)).symm
        change ∑ s ∈ Finset.range (mNSlots cfg.K), term s = _
        rw [hsp]
        dsimp only [specSet]
        rw [Finset.sum_insert h0_not_diag]
        have ht0 : term 0 = ((c0p : ℝ) - (c0n : ℝ)) / (SCALE : ℝ) := by
          simp [term, c0p, c0n, monVal_zero]
        rw [ht0]; ring
      have hdiag_bounds :
          -((qnSum : ℝ) / (SCALE : ℝ)) ≤ ∑ s ∈ diagSet, term s ∧
          ∑ s ∈ diagSet, term s ≤ (qpSum : ℝ) / (SCALE : ℝ) := by
        have hsingle : ∀ i : Fin 5,
            -((slot t.neg (mDiag cfg.K i) : ℝ) / (SCALE : ℝ)) ≤ term (mDiag cfg.K i) ∧
            term (mDiag cfg.K i) ≤ (slot t.pos (mDiag cfg.K i) : ℝ) / (SCALE : ℝ) := by
          intro i
          have hmv := (valid_diag hcfg.hK_ge i).2.2.2 z
          have hz2_0 : 0 ≤ z i ^ 2 := sq_nonneg (z i)
          have hz2_1 : z i ^ 2 ≤ 1 := by
            have := abs_le.mp (hz i); nlinarith only [this.1, this.2]
          have hp0 : (0 : ℝ) ≤ (slot t.pos (mDiag cfg.K i) : ℝ) / (SCALE : ℝ) := by positivity
          have hn0 : (0 : ℝ) ≤ (slot t.neg (mDiag cfg.K i) : ℝ) / (SCALE : ℝ) := by positivity
          dsimp only [term]
          rw [hmv, sub_div, sub_mul]
          constructor <;> nlinarith only [hz2_0, hz2_1, hp0, hn0]
        dsimp only [diagSet]
        rw [Finset.sum_image (fun i _ j _ hij => mDiag_injective hcfg.hK_ge hij)]
        rw [Fin.sum_univ_five]
        have s0 := hsingle 0; have s1 := hsingle 1; have s2 := hsingle 2
        have s3 := hsingle 3; have s4 := hsingle 4
        have d0 := hcfg.hdiag 0; have d1 := hcfg.hdiag 1; have d2 := hcfg.hdiag 2
        have d3 := hcfg.hdiag 3; have d4 := hcfg.hdiag 4
        simp only [SwarCfg.diag] at d0 d1 d2 d3 d4
        rw [← d0] at s0; rw [← d1] at s1; rw [← d2] at s2; rw [← d3] at s3; rw [← d4] at s4
        dsimp only [qpSum, qnSum]
        push_cast
        constructor <;> linarith only [s0.1, s0.2, s1.1, s1.2, s2.1, s2.2, s3.1, s3.2, s4.1, s4.2]
      have hother_bound :
          |∑ s ∈ Finset.range (mNSlots cfg.K) \ specSet, term s| ≤ (other : ℝ) / (SCALE : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hstep : ∑ s ∈ Finset.range (mNSlots cfg.K) \ specSet, |term s| ≤
            ∑ s ∈ Finset.range (mNSlots cfg.K) \ specSet,
              ((slot t.pos s : ℝ) + (slot t.neg s : ℝ)) / (SCALE : ℝ) := by
          refine Finset.sum_le_sum fun s _ => ?_
          dsimp only [term]
          rw [abs_mul, abs_div, abs_of_pos scale_pos_swar]
          have hm := monVal_abs_le_one cfg.K s hz
          have ha : |(slot t.pos s : ℝ) - (slot t.neg s : ℝ)| ≤
              (slot t.pos s : ℝ) + (slot t.neg s : ℝ) := by
            have hp0 : (0 : ℝ) ≤ (slot t.pos s : ℝ) := Nat.cast_nonneg _
            have hn0 : (0 : ℝ) ≤ (slot t.neg s : ℝ) := Nat.cast_nonneg _
            rw [abs_le]; constructor <;> linarith only [hp0, hn0]
          have hdiv := div_le_div_of_nonneg_right ha scale_pos_swar.le
          have hnn : 0 ≤ |(slot t.pos s : ℝ) - (slot t.neg s : ℝ)| / (SCALE : ℝ) := by positivity
          nlinarith only [hdiv, hm, hnn, abs_nonneg (monVal cfg.K s z)]
        refine hstep.trans ?_
        rw [← Finset.sum_div]
        have hcast : ∑ s ∈ Finset.range (mNSlots cfg.K) \ specSet,
            ((slot t.pos s : ℝ) + (slot t.neg s : ℝ)) = (other : ℝ) := by
          rw [← hother_eq]; push_cast; rfl
        rw [hcast]
      have hfe_abs := abs_le.mp (hfe z hz)
      have hoth_abs := abs_le.mp hother_bound
      refine ⟨hok.1.1, hok.1.2, ?_, ?_⟩
      · unfold toReal
        rw [Nat.cast_sub hchk.1.2, Nat.cast_add]
        dsimp only [negTot]
        push_cast
        unfold radReal at hfe_abs
        linarith only [heval_split, hdiag_bounds.1, hoth_abs.1, hfe_abs.1]
      · unfold toReal
        rw [Nat.cast_sub hchk.2, Nat.cast_add]
        dsimp only [posTot]
        push_cast
        unfold radReal at hfe_abs
        linarith only [heval_split, hdiag_bounds.2, hoth_abs.2, hfe_abs.2]
    · simp [hchk, MIv.top] at hok
  · simp [h1, MIv.top] at hok

lemma SwarTM.isPos_sound {cfg : SwarCfg} (hcfg : cfg.Valid) {t : SwarTM} {f : (Fin 5 → ℝ) → ℝ}
    (ht : t.Mem cfg f) (hp : t.isPos cfg = true) {z : Fin 5 → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    0 < f z :=
  MIv.isPos_sound (SwarTM.bound_sound hcfg ht hz) hp

lemma SwarTM.isNonneg_sound {cfg : SwarCfg} (hcfg : cfg.Valid) {t : SwarTM} {f : (Fin 5 → ℝ) → ℝ}
    (ht : t.Mem cfg f) (hn : t.isNonneg cfg = true) {z : Fin 5 → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    0 ≤ f z :=
  MIv.isNonneg_sound (SwarTM.bound_sound hcfg ht hz) hn

/-! #### 4.4 Ring Operations: `negate`, `add`, `sub`, `addIv`, `scale`, `mulIv`, `mul`, `sq` -/

/-- Exact O(1) negation: swap `(pos, neg)` with zero arithmetic. -/
@[inline] def SwarTM.negate (t : SwarTM) : SwarTM :=
  { t with pos := t.neg, neg := t.pos }

lemma SwarTM.negate_sound {cfg : SwarCfg} {t : SwarTM} {f : (Fin 5 → ℝ) → ℝ} (ht : t.Mem cfg f) :
    t.negate.Mem cfg (fun z => -f z) := by
  intro hok
  rcases ht hok with ⟨hp, hn, hvp, hvn, hdeg, hcap, hfe⟩
  refine ⟨hn, hp, hvn, hvp, fun d hd => by rw [Nat.add_comm]; exact hdeg d hd, hcap, fun z hz => ?_⟩
  have heq : evalPoly cfg.K t.neg t.pos z = -evalPoly cfg.K t.pos t.neg z := by
    unfold evalPoly; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => by ring
  rw [heq]
  have : -f z - -evalPoly cfg.K t.pos t.neg z = -(f z - evalPoly cfg.K t.pos t.neg z) := by ring
  rw [this, abs_neg]
  exact hfe z hz

/-- Fast SWAR addition: branchless `cancelOnlyWith` + zero-mul norm update (falls back to exact
`computeDegNorms` only if `a.l1Sum + b.l1Sum > L1_CAP`). -/
def SwarTM.add (cfg : SwarCfg) (a b : SwarTM) : SwarTM :=
  if a.ok && b.ok then
    let c := cancelOnlyWith cfg.topMask cfg.loMask (Nat.add a.pos b.pos) (Nat.add a.neg b.neg)
    let rad := Nat.add a.rad b.rad
    let m0 := Nat.add a.m0 b.m0
    let m1 := Nat.add a.m1 b.m1
    let m2 := Nat.add a.m2 b.m2
    let m3 := Nat.add a.m3 b.m3
    let m4 := Nat.add a.m4 b.m4
    if (m0 + m1 + m2 + m3 + m4).ble L1_CAP then
      ⟨c.1, c.2, rad, m0, m1, m2, m3, m4, true⟩
    else
      let dn := computeDegNorms cfg c.1 c.2
      if dn.total.ble L1_CAP then
        ⟨c.1, c.2, rad, dn.m0, dn.m1, dn.m2, dn.m3, dn.m4, true⟩
      else SwarTM.top
  else SwarTM.top

lemma SwarTM.add_sound {cfg : SwarCfg} (hcfg : cfg.Valid) {a b : SwarTM}
    {fa fb : (Fin 5 → ℝ) → ℝ} (ha : a.Mem cfg fa) (hb : b.Mem cfg fb) :
    (a.add cfg b).Mem cfg (fun z => fa z + fb z) := by
  intro hok
  unfold SwarTM.add at hok ⊢
  by_cases h1 : (a.ok && b.ok) = true
  · simp only [h1, ↓reduceIte] at hok ⊢
    simp only [Bool.and_eq_true] at h1
    rcases ha h1.1 with ⟨hap, han, hvap, hvan, hda, hca, hfa⟩
    rcases hb h1.2 with ⟨hbp, hbn, hvbp, hvbn, hdb, hcb, hfb⟩
    have hL1a := mem_l1_le hcfg ha h1.1
    have hL1b := mem_l1_le hcfg hb h1.2
    have h2Cap : 2 * L1_CAP < 2 ^ SW1 := by norm_num [L1_CAP, SW1]
    have hSW1_lt : 2 ^ SW1 < 2 ^ SW := Nat.pow_lt_pow_right Nat.one_lt_two (by decide)
    have hpa := add_lt_of_slot_add_lt hap hbp (fun s hs => by
      have h1' := Finset.single_le_sum (f := slot a.pos) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hs)
      have h2' := Finset.single_le_sum (f := slot b.pos) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hs)
      omega)
    have hna := add_lt_of_slot_add_lt han hbn (fun s hs => by
      have h1' := Finset.single_le_sum (f := slot a.neg) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hs)
      have h2' := Finset.single_le_sum (f := slot b.neg) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hs)
      omega)
    have hc := cancelOnlyWith_spec hcfg.htop_lt hcfg.htop hcfg.hlo_lt hcfg.hlo hpa.1 hna.1
      (fun s hs => by
        rw [hpa.2 s]
        have h1' := Finset.single_le_sum (f := slot a.pos) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr hs)
        have h2' := Finset.single_le_sum (f := slot b.pos) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr hs)
        omega)
      (fun s hs => by
        rw [hna.2 s]
        have h1' := Finset.single_le_sum (f := slot a.neg) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr hs)
        have h2' := Finset.single_le_sum (f := slot b.neg) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr hs)
        omega)
    set c := cancelOnlyWith cfg.topMask cfg.loMask (a.pos + b.pos) (a.neg + b.neg)
    have hvp_c : ValidSupport cfg.K c.1 := fun s hs => by
      rw [hc.2.2.1 s, hpa.2 s, hvap s hs, hvbp s hs]; simp
    have hvn_c : ValidSupport cfg.K c.2 := fun s hs => by
      rw [hc.2.2.2 s, hna.2 s, hvan s hs, hvbn s hs]; simp
    have heval_c : ∀ z, evalPoly cfg.K c.1 c.2 z =
        evalPoly cfg.K a.pos a.neg z + evalPoly cfg.K b.pos b.neg z := by
      intro z; unfold evalPoly; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hdiff : (slot c.1 s : ℝ) - (slot c.2 s : ℝ) =
          ((slot a.pos s : ℝ) - (slot a.neg s : ℝ)) +
          ((slot b.pos s : ℝ) - (slot b.neg s : ℝ)) := by
        rw [hc.2.2.1 s, hc.2.2.2 s, hpa.2 s, hna.2 s]
        by_cases hle : slot a.neg s + slot b.neg s ≤ slot a.pos s + slot b.pos s
        · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_sub hle]; push_cast; ring
        · have hge : slot a.pos s + slot b.pos s ≤ slot a.neg s + slot b.neg s := by omega
          rw [Nat.sub_eq_zero_of_le hge, Nat.cast_sub hge]; push_cast; ring
      rw [hdiff]; ring
    have hfe_c : ∀ z : Fin 5 → ℝ, (∀ i, |z i| ≤ 1) →
        |(fa z + fb z) - evalPoly cfg.K c.1 c.2 z| ≤ radReal (a.rad + b.rad) := by
      intro z hz
      rw [heval_c z, radReal_add]
      have h1' := hfa z hz; have h2' := hfb z hz
      have hrew : (fa z + fb z) - (evalPoly cfg.K a.pos a.neg z + evalPoly cfg.K b.pos b.neg z) =
          (fa z - evalPoly cfg.K a.pos a.neg z) + (fb z - evalPoly cfg.K b.pos b.neg z) := by ring
      rw [hrew]
      exact (abs_add_le _ _).trans (add_le_add h1' h2')
    have hslot_le : ∀ s, slot c.1 s + slot c.2 s ≤
        (slot a.pos s + slot a.neg s) + (slot b.pos s + slot b.neg s) := by
      intro s; rw [hc.2.2.1 s, hc.2.2.2 s, hpa.2 s, hna.2 s]; omega
    simp only [nat_add_eq] at hok ⊢
    by_cases hfast : ((a.m0 + b.m0) + (a.m1 + b.m1) + (a.m2 + b.m2) +
        (a.m3 + b.m3) + (a.m4 + b.m4)).ble L1_CAP = true
    · simp only [hfast, ↓reduceIte] at hok ⊢
      refine ⟨hc.1, hc.2.1, hvp_c, hvn_c, fun d hd => ?_, Nat.ble_eq.mp hfast, hfe_c⟩
      have hsum_d : degL1 cfg.K c.1 d + degL1 cfg.K c.2 d ≤
          (degL1 cfg.K a.pos d + degL1 cfg.K a.neg d) +
          (degL1 cfg.K b.pos d + degL1 cfg.K b.neg d) := by
        unfold degL1
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun u _ => hslot_le _
      have ha' := hda d hd; have hb' := hdb d hd
      have hdm : SwarTM.degM ⟨c.1, c.2, a.rad + b.rad, a.m0 + b.m0, a.m1 + b.m1, a.m2 + b.m2,
          a.m3 + b.m3, a.m4 + b.m4, true⟩ d = a.degM d + b.degM d := by
        rcases d with _ | _ | _ | _ | _ | d <;> rfl
      rw [hdm]; omega
    · simp only [hfast, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hsum160 : ∑ s ∈ Finset.range (mNSlots cfg.K), (slot c.1 s + slot c.2 s) < 2 ^ 160 := by
        have hle := Finset.sum_le_sum (s := Finset.range (mNSlots cfg.K))
          (fun s _ => hslot_le s)
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hle
        have : 2 * L1_CAP < 2 ^ 160 := by norm_num [L1_CAP]
        omega
      have hdn := computeDegNorms_spec hcfg hc.1 hc.2.1 hsum160
      set dn := computeDegNorms cfg c.1 c.2
      by_cases h2 : dn.total.ble L1_CAP = true
      · simp only [h2, ↓reduceIte] at hok ⊢
        refine ⟨hc.1, hc.2.1, hvp_c, hvn_c, fun d hd => ?_, Nat.ble_eq.mp h2, hfe_c⟩
        have heq := hdn.1 d hd
        rcases d with _ | _ | _ | _ | _ | d
        · exact le_of_eq heq
        · exact le_of_eq heq
        · exact le_of_eq heq
        · exact le_of_eq heq
        · exact le_of_eq heq
        · have := hcfg.hK_le; omega
      · simp [h2, SwarTM.top] at hok
  · simp [h1, SwarTM.top] at hok

/-- SWAR subtraction `a - b := a + (-b)`. -/
@[inline] def SwarTM.sub (cfg : SwarCfg) (a b : SwarTM) : SwarTM := a.add cfg b.negate

lemma SwarTM.sub_sound {cfg : SwarCfg} (hcfg : cfg.Valid) {a b : SwarTM}
    {fa fb : (Fin 5 → ℝ) → ℝ} (ha : a.Mem cfg fa) (hb : b.Mem cfg fb) :
    (a.sub cfg b).Mem cfg (fun z => fa z - fb z) := by
  have h := SwarTM.add_sound hcfg ha (SwarTM.negate_sound hb)
  have hfun : (fun z => fa z + -fb z) = (fun z => fa z - fb z) := funext fun z => by ring
  rwa [← hfun]

/-- Add a verified interval `I : MIv` to a `SwarTM`. -/
@[inline] def SwarTM.addIv (cfg : SwarCfg) (a : SwarTM) (I : MIv) : SwarTM :=
  a.add cfg (SwarTM.fromIv I)

lemma SwarTM.addIv_sound {cfg : SwarCfg} (hcfg : cfg.Valid) {a : SwarTM} {I : MIv}
    {f : (Fin 5 → ℝ) → ℝ} {c : ℝ} (ha : a.Mem cfg f) (hI : I.Mem c) :
    (a.addIv cfg I).Mem cfg (fun z => f z + c) :=
  SwarTM.add_sound hcfg ha (SwarTM.fromIv_sound hcfg hI)

/-- Fast scalar multiplication by an offset-binary `Nat` code `c` (`inRange c`):
only 2 tiny scalar `Nat.mul`s + `shiftSlotsByWith` (zero `cancelOnly`!). -/
def SwarTM.scale (cfg : SwarCfg) (t : SwarTM) (c : Nat) : SwarTM :=
  if t.ok && inRange c then
    let v := nabs c
    let pOut := shiftSlotsByWith cfg.keepMask (Nat.mul t.pos v) B_SHIFT
    let nOut := shiftSlotsByWith cfg.keepMask (Nat.mul t.neg v) B_SHIFT
    let rad := Nat.add (rmulHi t.rad v) (Nat.mul 2 cfg.nMon)
    let m0 := rmulHi t.m0 v
    let m1 := rmulHi t.m1 v
    let m2 := rmulHi t.m2 v
    let m3 := rmulHi t.m3 v
    let m4 := rmulHi t.m4 v
    let pF := if BIAS.ble c then pOut else nOut
    let nF := if BIAS.ble c then nOut else pOut
    if (m0 + m1 + m2 + m3 + m4).ble L1_CAP then
      ⟨pF, nF, rad, m0, m1, m2, m3, m4, true⟩
    else
      let dn := computeDegNorms cfg pF nF
      if dn.total.ble L1_CAP then
        ⟨pF, nF, rad, dn.m0, dn.m1, dn.m2, dn.m3, dn.m4, true⟩
      else SwarTM.top
  else SwarTM.top

lemma SwarTM.scale_sound {cfg : SwarCfg} (hcfg : cfg.Valid) {t : SwarTM} {f : (Fin 5 → ℝ) → ℝ}
    (ht : t.Mem cfg f) (c : Nat) :
    (t.scale cfg c).Mem cfg (fun z => toReal c * f z) := by
  intro hok
  unfold SwarTM.scale at hok ⊢
  by_cases h1 : (t.ok && inRange c) = true
  · simp only [h1, ↓reduceIte] at hok ⊢
    simp only [Bool.and_eq_true] at h1
    rcases ht h1.1 with ⟨hp, hn, hvp, hvn, hdt, hcap, hfe⟩
    have hL1 := mem_l1_le hcfg ht h1.1
    have hv : nabs c ≤ MAX_V := nabs_le_of_inRange h1.2
    have hCapMax : L1_CAP * MAX_V < 2 ^ SW := by norm_num [L1_CAP, MAX_V, SW]
    have hpm := slot_mul_scalar hp (fun s hs => by
      have h1' := Finset.single_le_sum (f := slot t.pos) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hs)
      have hmul := Nat.mul_le_mul (le_trans h1' (by omega : _ ≤ L1_CAP)) hv
      omega)
    have hnm := slot_mul_scalar hn (fun s hs => by
      have h1' := Finset.single_le_sum (f := slot t.neg) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hs)
      have hmul := Nat.mul_le_mul (le_trans h1' (by omega : _ ≤ L1_CAP)) hv
      omega)
    have hvp_m : ValidSupport cfg.K (t.pos * nabs c) := fun s hs => by
      rw [hpm.2 s, hvp s hs, zero_mul]
    have hvn_m : ValidSupport cfg.K (t.neg * nabs c) := fun s hs => by
      rw [hnm.2 s, hvn s hs, zero_mul]
    have hsh_lt : B_SHIFT < SW := by decide
    have hmk_eq : ∀ s, slot cfg.keepMask s =
        if s < mNSlots cfg.K then 2 ^ (SW - B_SHIFT) - 1 else 0 := hcfg.hkeep
    have hsp := shiftSlotsByWith_spec hsh_lt hpm.1 hcfg.hkeep_lt hmk_eq
    have hsn := shiftSlotsByWith_spec hsh_lt hnm.1 hcfg.hkeep_lt hmk_eq
    set pOut := shiftSlotsByWith cfg.keepMask (t.pos * nabs c) B_SHIFT
    set nOut := shiftSlotsByWith cfg.keepMask (t.neg * nabs c) B_SHIFT
    have hvp_o : ValidSupport cfg.K pOut := fun s hs => by
      rw [hsp.2 s, hvp_m s hs]; simp
    have hvn_o : ValidSupport cfg.K nOut := fun s hs => by
      rw [hsn.2 s, hvn_m s hs]; simp
    have hdeg_le : ∀ d ≤ cfg.K,
        degL1 cfg.K pOut d + degL1 cfg.K nOut d ≤ rmulHi (t.degM d) (nabs c) := by
      intro d hd
      unfold degL1
      rw [← Finset.sum_add_distrib]
      have hle1 : ∑ u ∈ Finset.range (mStride cfg.K),
          (slot pOut (d * mStride cfg.K + u) + slot nOut (d * mStride cfg.K + u)) ≤
          (degL1 cfg.K t.pos d + degL1 cfg.K t.neg d) * nabs c / 2 ^ B_SHIFT := by
        have hmul_sum : (∑ u ∈ Finset.range (mStride cfg.K),
            (slot pOut (d * mStride cfg.K + u) + slot nOut (d * mStride cfg.K + u))) * 2 ^ B_SHIFT ≤
            (degL1 cfg.K t.pos d + degL1 cfg.K t.neg d) * nabs c := by
          rw [Finset.sum_mul]
          unfold degL1
          rw [← Finset.sum_add_distrib, Finset.sum_mul]
          refine Finset.sum_le_sum fun u _ => ?_
          rw [hsp.2 _, hsn.2 _, hpm.2 _, hnm.2 _, add_mul, add_mul]
          have ha1 := Nat.div_mul_le_self (slot t.pos (d * mStride cfg.K + u) * nabs c) (2 ^ B_SHIFT)
          have ha2 := Nat.div_mul_le_self (slot t.neg (d * mStride cfg.K + u) * nabs c) (2 ^ B_SHIFT)
          omega
        exact (Nat.le_div_iff_mul_le (by positivity)).mpr hmul_sum
      have hle2 : (degL1 cfg.K t.pos d + degL1 cfg.K t.neg d) * nabs c / 2 ^ B_SHIFT ≤
          rmulHi (t.degM d) (nabs c) := by
        unfold rmulHi
        rw [Nat.shiftRight_eq_div_pow]
        have h1' : (degL1 cfg.K t.pos d + degL1 cfg.K t.neg d) * nabs c ≤
            t.degM d * nabs c + SCALE_SUB1 := by
          have := Nat.mul_le_mul_right (nabs c) (hdt d hd); omega
        exact Nat.div_le_div_right h1'
      exact hle1.trans hle2
    have hsum160 : ∑ s ∈ Finset.range (mNSlots cfg.K), (slot pOut s + slot nOut s) < 2 ^ 160 := by
      rw [Finset.sum_add_distrib, sum_nSlots_eq_sum_degL1, sum_nSlots_eq_sum_degL1,
        ← Finset.sum_add_distrib]
      have h1' : ∑ d ∈ Finset.range (cfg.K + 1), (degL1 cfg.K pOut d + degL1 cfg.K nOut d) ≤
          ∑ d ∈ Finset.range (cfg.K + 1), (degL1 cfg.K t.pos d + degL1 cfg.K t.neg d) * nabs c := by
        refine Finset.sum_le_sum fun d _ => ?_
        unfold degL1
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_mul]
        refine Finset.sum_le_sum fun u _ => ?_
        rw [hsp.2 _, hsn.2 _, hpm.2 _, hnm.2 _, add_mul]
        exact Nat.add_le_add (Nat.div_le_self _ _) (Nat.div_le_self _ _)
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← sum_nSlots_eq_sum_degL1,
        ← sum_nSlots_eq_sum_degL1] at h1'
      have h2' : L1_CAP * MAX_V < 2 ^ 160 := by norm_num [L1_CAP, MAX_V]
      have h3' := Nat.mul_le_mul (le_trans hL1 hcap) hv
      omega
    have herr_pos : ∀ z : Fin 5 → ℝ, (∀ i, |z i| ≤ 1) →
        |radReal (nabs c) * f z - evalPoly cfg.K pOut nOut z| ≤
          radReal (rmulHi t.rad (nabs c) + 2 * cfg.nMon) := by
      intro z hz
      have hpoly_m : evalPoly cfg.K (t.pos * nabs c) (t.neg * nabs c) z / (2 : ℝ) ^ B_SHIFT =
          radReal (nabs c) * evalPoly cfg.K t.pos t.neg z := by
        unfold evalPoly radReal
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hpm.2 s, hnm.2 s, ← scale_eq_two_pow]
        push_cast; ring
      have hsh_err := (evalPoly_shift_err hcfg hsh_lt hcfg.hkeep_lt hmk_eq
        hpm.1 hnm.1 hvp_m hvn_m hz).2
      rw [hpoly_m] at hsh_err
      have hfe_z := hfe z hz
      have hmul_err : |radReal (nabs c) * f z - radReal (nabs c) * evalPoly cfg.K t.pos t.neg z| ≤
          radReal (rmulHi t.rad (nabs c)) := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (radReal_nonneg _)]
        have h1' := mul_le_mul_of_nonneg_left hfe_z (radReal_nonneg (nabs c))
        rw [mul_comm] at h1'
        exact h1'.trans (le_rmulHi t.rad (nabs c))
      rw [radReal_add]
      have htri : |radReal (nabs c) * f z - evalPoly cfg.K pOut nOut z| ≤
          |radReal (nabs c) * f z - radReal (nabs c) * evalPoly cfg.K t.pos t.neg z| +
          |radReal (nabs c) * evalPoly cfg.K t.pos t.neg z - evalPoly cfg.K pOut nOut z| := by
        have : radReal (nabs c) * f z - evalPoly cfg.K pOut nOut z =
            (radReal (nabs c) * f z - radReal (nabs c) * evalPoly cfg.K t.pos t.neg z) +
            (radReal (nabs c) * evalPoly cfg.K t.pos t.neg z - evalPoly cfg.K pOut nOut z) := by ring
        rw [this]; exact abs_add_le _ _
      linarith only [htri, hmul_err, hsh_err]
    set pF := if BIAS.ble c then pOut else nOut
    set nF := if BIAS.ble c then nOut else pOut
    have hF_props :
        pF < 2 ^ (mNSlots cfg.K * SW) ∧ nF < 2 ^ (mNSlots cfg.K * SW) ∧
        ValidSupport cfg.K pF ∧ ValidSupport cfg.K nF ∧
        (∀ d ≤ cfg.K, degL1 cfg.K pF d + degL1 cfg.K nF d ≤ rmulHi (t.degM d) (nabs c)) ∧
        (∑ s ∈ Finset.range (mNSlots cfg.K), (slot pF s + slot nF s) < 2 ^ 160) ∧
        (∀ z : Fin 5 → ℝ, (∀ i, |z i| ≤ 1) →
          |toReal c * f z - evalPoly cfg.K pF nF z| ≤
            radReal (rmulHi t.rad (nabs c) + 2 * cfg.nMon)) := by
      by_cases hge : BIAS ≤ c
      · have hb : BIAS.ble c = true := (ble_bias_true c).mpr hge
        have hpF : pF = pOut := by simp [pF, hb]
        have hnF : nF = nOut := by simp [nF, hb]
        rw [hpF, hnF, (toReal_eq_sign_nabs c).1 hge]
        exact ⟨hsp.1, hsn.1, hvp_o, hvn_o, hdeg_le, hsum160, herr_pos⟩
      · have hlt : c < BIAS := Nat.lt_of_not_ge hge
        have hb : BIAS.ble c = false := (ble_bias_false c).mpr hlt
        have hpF : pF = nOut := by simp [pF, hb]
        have hnF : nF = pOut := by simp [nF, hb]
        rw [hpF, hnF, (toReal_eq_sign_nabs c).2 hlt]
        refine ⟨hsn.1, hsp.1, hvn_o, hvp_o,
          fun d hd => by rw [Nat.add_comm]; exact hdeg_le d hd,
          by simpa only [Nat.add_comm] using hsum160, fun z hz => ?_⟩
        have hneg : evalPoly cfg.K nOut pOut z = -evalPoly cfg.K pOut nOut z := by
          unfold evalPoly; rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun s _ => by ring
        rw [hneg]
        have : -radReal (nabs c) * f z - -evalPoly cfg.K pOut nOut z =
            -(radReal (nabs c) * f z - evalPoly cfg.K pOut nOut z) := by ring
        rw [this, abs_neg]
        exact herr_pos z hz
    simp only [nat_mul_eq, nat_add_eq] at hok ⊢
    by_cases hfast :
        (rmulHi t.m0 (nabs c) + rmulHi t.m1 (nabs c) + rmulHi t.m2 (nabs c) +
          rmulHi t.m3 (nabs c) + rmulHi t.m4 (nabs c)).ble L1_CAP = true
    · simp only [hfast, ↓reduceIte] at hok ⊢
      refine ⟨hF_props.1, hF_props.2.1, hF_props.2.2.1, hF_props.2.2.2.1,
        fun d hd => ?_, Nat.ble_eq.mp hfast, hF_props.2.2.2.2.2.2⟩
      have hdm : SwarTM.degM ⟨pF, nF, rmulHi t.rad (nabs c) + 2 * cfg.nMon,
          rmulHi t.m0 (nabs c), rmulHi t.m1 (nabs c), rmulHi t.m2 (nabs c),
          rmulHi t.m3 (nabs c), rmulHi t.m4 (nabs c), true⟩ d = rmulHi (t.degM d) (nabs c) := by
        rcases d with _ | _ | _ | _ | _ | d
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · have := hcfg.hK_le; omega
      rw [hdm]; exact hF_props.2.2.2.2.1 d hd
    · simp only [hfast, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hdn := computeDegNorms_spec hcfg hF_props.1 hF_props.2.1 hF_props.2.2.2.2.2.1
      set dn := computeDegNorms cfg pF nF
      by_cases h2 : dn.total.ble L1_CAP = true
      · simp only [h2, ↓reduceIte] at hok ⊢
        refine ⟨hF_props.1, hF_props.2.1, hF_props.2.2.1, hF_props.2.2.2.1,
          fun d hd => ?_, Nat.ble_eq.mp h2, hF_props.2.2.2.2.2.2⟩
        have heq := hdn.1 d hd
        rcases d with _ | _ | _ | _ | _ | d
        · exact le_of_eq heq
        · exact le_of_eq heq
        · exact le_of_eq heq
        · exact le_of_eq heq
        · exact le_of_eq heq
        · have := hcfg.hK_le; omega
      · simp [h2, SwarTM.top] at hok
  · simp [h1, SwarTM.top] at hok

/-- Multiply a `SwarTM` by a verified interval `I : MIv` (zero packed-poly multiplications!). -/
def SwarTM.mulIv (cfg : SwarCfg) (t : SwarTM) (I : MIv) : SwarTM :=
  if t.ok && I.ok then
    let mr := I.midRad
    let sc := t.scale cfg mr.1
    if sc.ok then
      let fBnd := t.l1Sum + t.rad
      { sc with rad := Nat.add sc.rad (rmulHi mr.2 fBnd) }
    else SwarTM.top
  else SwarTM.top

lemma SwarTM.mulIv_sound {cfg : SwarCfg} (hcfg : cfg.Valid) {t : SwarTM} {I : MIv}
    {f : (Fin 5 → ℝ) → ℝ} {c : ℝ} (ht : t.Mem cfg f) (hI : I.Mem c) :
    (t.mulIv cfg I).Mem cfg (fun z => c * f z) := by
  intro hok
  unfold SwarTM.mulIv at hok ⊢
  by_cases h1 : (t.ok && I.ok) = true
  · simp only [h1, ↓reduceIte] at hok ⊢
    simp only [Bool.and_eq_true] at h1
    set mr := I.midRad
    set sc := t.scale cfg mr.1
    by_cases h2 : sc.ok = true
    · simp only [h2, ↓reduceIte] at hok ⊢
      have ⟨_, hmr⟩ := MIv.midRad_sound hI h1.2
      rcases SwarTM.scale_sound hcfg ht mr.1 h2 with ⟨p1, p2, p3, p4, p5, p6, hfe⟩
      refine ⟨p1, p2, p3, p4, p5, p6, fun z hz => ?_⟩
      have hf := mem_f_abs_le hcfg ht h1.1 hz
      have hsc := hfe z hz
      have hmul : |c * f z - toReal mr.1 * f z| ≤ radReal (rmulHi mr.2 (t.l1Sum + t.rad)) := by
        rw [← sub_mul, abs_mul]
        have h1' := mul_le_mul hmr hf (abs_nonneg _) (radReal_nonneg _)
        exact h1'.trans (le_rmulHi mr.2 (t.l1Sum + t.rad))
      rw [nat_add_eq, radReal_add]
      have htri : |c * f z - evalPoly cfg.K sc.pos sc.neg z| ≤
          |c * f z - toReal mr.1 * f z| + |toReal mr.1 * f z - evalPoly cfg.K sc.pos sc.neg z| := by
        have : c * f z - evalPoly cfg.K sc.pos sc.neg z =
            (c * f z - toReal mr.1 * f z) + (toReal mr.1 * f z - evalPoly cfg.K sc.pos sc.neg z) :=
          by ring
        rw [this]; exact abs_add_le _ _
      linarith only [htri, hmul, hsc]
    · simp [h2, SwarTM.top] at hok
  · simp [h1, SwarTM.top] at hok

/-- Exact degree-`> K` truncation product sum `∑_{d1 + d2 > K} m_{d1}(a) * m_{d2}(b)`. -/
@[inline] def tailMag (K : Nat) (a b : SwarTM) : Nat :=
  match K with
  | 2 => a.m1 * b.m2 + a.m2 * (b.m1 + b.m2)
  | 3 => a.m1 * b.m3 + a.m2 * (b.m2 + b.m3) + a.m3 * (b.m1 + b.m2 + b.m3)
  | 4 => a.m1 * b.m4 + a.m2 * (b.m3 + b.m4) + a.m3 * (b.m2 + b.m3 + b.m4) +
         a.m4 * (b.m1 + b.m2 + b.m3 + b.m4)
  | _ => a.l1Sum * b.l1Sum

/-- 3-multiplication Karatsuba SWAR Taylor model multiplication (`K = 2, 3, 4`). -/
def SwarTM.mul (cfg : SwarCfg) (a b : SwarTM) : SwarTM :=
  if a.ok && b.ok then
    let lim := cfg.limMask
    let pp := Nat.land (Nat.mul a.pos b.pos) lim
    let nn := Nat.land (Nat.mul a.neg b.neg) lim
    let cross := Nat.land (Nat.mul (Nat.add a.pos a.neg) (Nat.add b.pos b.neg)) lim
    let pRaw := Nat.add pp nn
    let nRaw := Nat.sub cross pRaw
    let c := cancelOnlyWith cfg.topMask cfg.loMask pRaw nRaw
    let pOut := shiftSlotsByWith cfg.keepMask c.1 B_SHIFT
    let nOut := shiftSlotsByWith cfg.keepMask c.2 B_SHIFT
    let dn := computeDegNorms cfg pOut nOut
    if dn.total.ble L1_CAP then
      let aTot := a.l1Sum
      let bTot := b.l1Sum
      let tail := (tailMag cfg.K a b + SCALE_SUB1) >>> B_SHIFT
      let rad := rmulHi a.rad bTot + rmulHi b.rad aTot + rmulHi a.rad b.rad + tail + cfg.nMon
      ⟨pOut, nOut, rad, dn.m0, dn.m1, dn.m2, dn.m3, dn.m4, true⟩
    else SwarTM.top
  else SwarTM.top

/-- 3-squaring Karatsuba SWAR Taylor model squaring (`a.mul cfg a`). -/
@[inline] def SwarTM.sq (cfg : SwarCfg) (a : SwarTM) : SwarTM := a.mul cfg a

private lemma tailMag_ge_sum {K : Nat} (hK2 : 2 ≤ K) (hK4 : K ≤ 4) (a b : SwarTM) :
    ∑ d1 ∈ Finset.range (K + 1),
      ∑ d2 ∈ (Finset.range (K + 1)).filter (fun d2 => K < d1 + d2),
        a.degM d1 * b.degM d2 ≤ tailMag K a b := by
  have hKcases : K = 2 ∨ K = 3 ∨ K = 4 := by omega
  rcases hKcases with rfl | rfl | rfl
  · have : ∑ d1 ∈ Finset.range 3,
        ∑ d2 ∈ (Finset.range 3).filter (fun d2 => 2 < d1 + d2), a.degM d1 * b.degM d2 =
        a.m1 * b.m2 + a.m2 * (b.m1 + b.m2) := by
      simp [Finset.sum_filter, Finset.sum_range_succ, SwarTM.degM]; ring
    rw [this]; exact le_rfl
  · have : ∑ d1 ∈ Finset.range 4,
        ∑ d2 ∈ (Finset.range 4).filter (fun d2 => 3 < d1 + d2), a.degM d1 * b.degM d2 =
        a.m1 * b.m3 + a.m2 * (b.m2 + b.m3) + a.m3 * (b.m1 + b.m2 + b.m3) := by
      simp [Finset.sum_filter, Finset.sum_range_succ, SwarTM.degM]; ring
    rw [this]; exact le_rfl
  · have : ∑ d1 ∈ Finset.range 5,
        ∑ d2 ∈ (Finset.range 5).filter (fun d2 => 4 < d1 + d2), a.degM d1 * b.degM d2 =
        a.m1 * b.m4 + a.m2 * (b.m3 + b.m4) + a.m3 * (b.m2 + b.m3 + b.m4) +
          a.m4 * (b.m1 + b.m2 + b.m3 + b.m4) := by
      simp [Finset.sum_filter, Finset.sum_range_succ, SwarTM.degM]; ring
    rw [this]; exact le_rfl

lemma SwarTM.mul_sound {cfg : SwarCfg} (hcfg : cfg.Valid) {a b : SwarTM}
    {fa fb : (Fin 5 → ℝ) → ℝ} (ha : a.Mem cfg fa) (hb : b.Mem cfg fb) :
    (a.mul cfg b).Mem cfg (fun z => fa z * fb z) := by
  intro hok
  unfold SwarTM.mul at hok ⊢
  by_cases h1 : (a.ok && b.ok) = true
  · simp only [h1, ↓reduceIte] at hok ⊢
    simp only [Bool.and_eq_true] at h1
    rcases ha h1.1 with ⟨hap, han, hvap, hvan, hda, hca, hfa⟩
    rcases hb h1.2 with ⟨hbp, hbn, hvbp, hvbn, hdb, hcb, hfb⟩
    have hL1a : (∑ i ∈ Finset.range (mNSlots cfg.K), slot a.pos i) +
        (∑ i ∈ Finset.range (mNSlots cfg.K), slot a.neg i) ≤ L1_CAP :=
      (mem_l1_le hcfg ha h1.1).trans hca
    have hL1b : (∑ j ∈ Finset.range (mNSlots cfg.K), slot b.pos j) +
        (∑ j ∈ Finset.range (mNSlots cfg.K), slot b.neg j) ≤ L1_CAP :=
      (mem_l1_le hcfg hb h1.2).trans hcb
    have hkar := karatsuba_masked_spec hap han hbp hbn hL1a hL1b
    dsimp only at hkar
    set lim := 2 ^ (mNSlots cfg.K * SW) - 1
    set pp := (a.pos * b.pos) &&& lim
    set nn := (a.neg * b.neg) &&& lim
    set cross := ((a.pos + a.neg) * (b.pos + b.neg)) &&& lim
    set pRaw := pp + nn
    set nRaw := cross - pRaw
    set c := cancelOnlyWith cfg.topMask cfg.loMask pRaw nRaw
    have hlim_eq : cfg.limMask = lim := hcfg.hlim
    have hc := cancelOnlyWith_spec hcfg.htop_lt hcfg.htop hcfg.hlo_lt hcfg.hlo
      hkar.1 hkar.2.1 hkar.2.2.1 hkar.2.2.2.1
    have hsh_lt : B_SHIFT < SW := by decide
    have hmk_eq : ∀ s, slot cfg.keepMask s =
        if s < mNSlots cfg.K then 2 ^ (SW - B_SHIFT) - 1 else 0 := hcfg.hkeep
    have hsp := shiftSlotsByWith_spec hsh_lt hc.1 hcfg.hkeep_lt hmk_eq
    have hsn := shiftSlotsByWith_spec hsh_lt hc.2.1 hcfg.hkeep_lt hmk_eq
    set pOut := shiftSlotsByWith cfg.keepMask c.1 B_SHIFT
    set nOut := shiftSlotsByWith cfg.keepMask c.2 B_SHIFT
    -- ValidSupport preservation: any pair `(i, s - i)` summing to an invalid `s < mNSlots K`
    -- must have either `i` or `s - i` invalid!
    have hvp_raw : ValidSupport cfg.K pRaw := by
      intro s hs
      by_cases hslt : s < mNSlots cfg.K
      · rw [hkar.2.2.2.2.1 s hslt]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hile : i ≤ s := by have := Finset.mem_range.mp hi; omega
        cases hvi : isValidSlot cfg.K i
        · rw [hvap i hvi, hvan i hvi]; simp
        · cases hvj : isValidSlot cfg.K (s - i)
          · rw [hvbp (s - i) hvj, hvbn (s - i) hvj]; simp
          · have hcl := valid_add_closed hvi hvj
            by_cases hdeg : slotDeg cfg.K i + slotDeg cfg.K (s - i) ≤ cfg.K
            · have hvadd := (hcl.1 hdeg).2.1
              have hsum : i + (s - i) = s := by omega
              rw [hsum] at hvadd; rw [hvadd] at hs; exact absurd hs (by decide)
            · have hge := hcl.2 (by omega)
              have hsum : i + (s - i) = s := by omega
              omega
      · exact slot_eq_zero_of_lt (lt_of_lt_of_le hkar.1 (Nat.pow_le_pow_right (by norm_num)
          (Nat.mul_le_mul_right SW (Nat.le_of_not_lt hslt))))
    have hvn_raw : ValidSupport cfg.K nRaw := by
      intro s hs
      by_cases hslt : s < mNSlots cfg.K
      · rw [hkar.2.2.2.2.2 s hslt]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hile : i ≤ s := by have := Finset.mem_range.mp hi; omega
        cases hvi : isValidSlot cfg.K i
        · rw [hvap i hvi, hvan i hvi]; simp
        · cases hvj : isValidSlot cfg.K (s - i)
          · rw [hvbp (s - i) hvj, hvbn (s - i) hvj]; simp
          · have hcl := valid_add_closed hvi hvj
            by_cases hdeg : slotDeg cfg.K i + slotDeg cfg.K (s - i) ≤ cfg.K
            · have hvadd := (hcl.1 hdeg).2.1
              have hsum : i + (s - i) = s := by omega
              rw [hsum] at hvadd; rw [hvadd] at hs; exact absurd hs (by decide)
            · have hge := hcl.2 (by omega)
              have hsum : i + (s - i) = s := by omega
              omega
      · exact slot_eq_zero_of_lt (lt_of_lt_of_le hkar.2.1 (Nat.pow_le_pow_right (by norm_num)
          (Nat.mul_le_mul_right SW (Nat.le_of_not_lt hslt))))
    have hvp_c : ValidSupport cfg.K c.1 := fun s hs => by rw [hc.2.2.1 s, hvp_raw s hs]; simp
    have hvn_c : ValidSupport cfg.K c.2 := fun s hs => by rw [hc.2.2.2 s, hvn_raw s hs]; simp
    have hvp_o : ValidSupport cfg.K pOut := fun s hs => by rw [hsp.2 s, hvp_c s hs]; simp
    have hvn_o : ValidSupport cfg.K nOut := fun s hs => by rw [hsn.2 s, hvn_c s hs]; simp
    -- Bound total sum of `pOut + nOut` `< 2^160` for `computeDegNorms_spec`!
    have hsum160 : ∑ s ∈ Finset.range (mNSlots cfg.K), (slot pOut s + slot nOut s) < 2 ^ 160 := by
      have htot_raw : ∑ s ∈ Finset.range (mNSlots cfg.K), (slot pRaw s + slot nRaw s) ≤
          L1_CAP * L1_CAP := by
        have hstep : ∑ s ∈ Finset.range (mNSlots cfg.K), (slot pRaw s + slot nRaw s) ≤
            ((∑ i ∈ Finset.range (mNSlots cfg.K), slot a.pos i) +
              (∑ i ∈ Finset.range (mNSlots cfg.K), slot a.neg i)) *
            ((∑ j ∈ Finset.range (mNSlots cfg.K), slot b.pos j) +
              (∑ j ∈ Finset.range (mNSlots cfg.K), slot b.neg j)) := by
          have hrew : ∑ s ∈ Finset.range (mNSlots cfg.K), (slot pRaw s + slot nRaw s) =
              ∑ s ∈ Finset.range (mNSlots cfg.K),
                ∑ i ∈ Finset.range (s + 1),
                  (slot a.pos i + slot a.neg i) * (slot b.pos (s - i) + slot b.neg (s - i)) := by
            refine Finset.sum_congr rfl fun s hs => ?_
            have hslt := Finset.mem_range.mp hs
            rw [hkar.2.2.2.2.1 s hslt, hkar.2.2.2.2.2 s hslt, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [hrew]
          have hfib : ∑ s ∈ Finset.range (mNSlots cfg.K),
              ∑ i ∈ Finset.range (s + 1),
                (slot a.pos i + slot a.neg i) * (slot b.pos (s - i) + slot b.neg (s - i)) ≤
              ∑ p ∈ Finset.range (mNSlots cfg.K) ×ˢ Finset.range (mNSlots cfg.K),
                (slot a.pos p.1 + slot a.neg p.1) * (slot b.pos p.2 + slot b.neg p.2) := by
            have hbi : ∑ s ∈ Finset.range (mNSlots cfg.K),
                ∑ i ∈ Finset.range (s + 1),
                  (slot a.pos i + slot a.neg i) * (slot b.pos (s - i) + slot b.neg (s - i)) =
                ∑ p ∈ (Finset.range (mNSlots cfg.K) ×ˢ Finset.range (mNSlots cfg.K)).filter
                    (fun p => p.1 + p.2 < mNSlots cfg.K),
                  (slot a.pos p.1 + slot a.neg p.1) * (slot b.pos p.2 + slot b.neg p.2) := by
              rw [Finset.sum_sigma']
              refine Finset.sum_bij (fun q _ => (q.2, q.1 - q.2)) ?_ ?_ ?_ ?_
              · intro q hq
                simp only [Finset.mem_sigma, Finset.mem_range] at hq
                simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
              · intro q1 hq1 q2 hq2 heq
                simp only [Finset.mem_sigma, Finset.mem_range] at hq1 hq2
                simp only [Prod.mk.injEq] at heq
                exact Sigma.ext (by omega) (heq_of_eq heq.1)
              · intro p hp
                simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
                refine ⟨⟨p.1 + p.2, p.1⟩, ?_, ?_⟩
                · simp only [Finset.mem_sigma, Finset.mem_range]; omega
                · have hp2 : p.1 + p.2 - p.1 = p.2 := by omega
                  exact Prod.ext rfl hp2
              · intro _ _; rfl
            rw [hbi]
            exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          refine hfib.trans ?_
          have hpull : ∑ x ∈ Finset.range (mNSlots cfg.K),
              (slot a.pos x + slot a.neg x) *
                ((∑ y ∈ Finset.range (mNSlots cfg.K), slot b.pos y) +
                 (∑ y ∈ Finset.range (mNSlots cfg.K), slot b.neg y)) =
              ((∑ x ∈ Finset.range (mNSlots cfg.K), slot a.pos x) +
               (∑ x ∈ Finset.range (mNSlots cfg.K), slot a.neg x)) *
              ((∑ y ∈ Finset.range (mNSlots cfg.K), slot b.pos y) +
               (∑ y ∈ Finset.range (mNSlots cfg.K), slot b.neg y)) := by
            rw [← Finset.sum_mul, Finset.sum_add_distrib]
          have hmid : ∑ x ∈ Finset.range (mNSlots cfg.K),
              ∑ y ∈ Finset.range (mNSlots cfg.K),
                (slot a.pos x + slot a.neg x) * (slot b.pos y + slot b.neg y) =
              ∑ x ∈ Finset.range (mNSlots cfg.K),
                (slot a.pos x + slot a.neg x) *
                  ((∑ y ∈ Finset.range (mNSlots cfg.K), slot b.pos y) +
                   (∑ y ∈ Finset.range (mNSlots cfg.K), slot b.neg y)) := by
            refine Finset.sum_congr rfl fun x _ => by
              rw [← Finset.mul_sum, Finset.sum_add_distrib]
          rw [Finset.sum_product, hmid, hpull]
        exact hstep.trans (Nat.mul_le_mul hL1a hL1b)
      have hdiv_le : (∑ s ∈ Finset.range (mNSlots cfg.K), (slot pOut s + slot nOut s)) *
          2 ^ B_SHIFT ≤ L1_CAP * L1_CAP := by
        refine le_trans ?_ htot_raw
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun s _ => ?_
        rw [hsp.2 s, hsn.2 s, add_mul]
        have h1' := Nat.div_mul_le_self (slot c.1 s) (2 ^ B_SHIFT)
        have h2' := Nat.div_mul_le_self (slot c.2 s) (2 ^ B_SHIFT)
        have hle1 : slot c.1 s ≤ slot pRaw s := by rw [hc.2.2.1 s]; exact Nat.sub_le _ _
        have hle2 : slot c.2 s ≤ slot nRaw s := by rw [hc.2.2.2 s]; exact Nat.sub_le _ _
        omega
      have hcap_lt : L1_CAP * L1_CAP < 2 ^ 160 * 2 ^ B_SHIFT := by
        norm_num [L1_CAP, B_SHIFT]
      have : (∑ s ∈ Finset.range (mNSlots cfg.K), (slot pOut s + slot nOut s)) * 2 ^ B_SHIFT <
          2 ^ 160 * 2 ^ B_SHIFT := lt_of_le_of_lt hdiv_le hcap_lt
      exact Nat.lt_of_mul_lt_mul_right this
    have hdn := computeDegNorms_spec hcfg hsp.1 hsn.1 hsum160
    set dn := computeDegNorms cfg pOut nOut
    simp only [nat_land_eq, nat_mul_eq, nat_add_eq, nat_sub_eq, hlim_eq] at hok ⊢
    by_cases hcap_ok : dn.total.ble L1_CAP = true
    · simp only [hcap_ok, ↓reduceIte] at hok ⊢
      refine ⟨hsp.1, hsn.1, hvp_o, hvn_o, fun d hd => ?_, Nat.ble_eq.mp hcap_ok, fun z hz => ?_⟩
      · have heq := hdn.1 d hd
        rcases d with _ | _ | _ | _ | _ | d
        · exact le_of_eq heq
        · exact le_of_eq heq
        · exact le_of_eq heq
        · exact le_of_eq heq
        · exact le_of_eq heq
        · have := hcfg.hK_le; omega
      · -- Exact polynomial product decomposition `Pa * Pb = evalPoly(c)/2^50 + tail`!
        let A : Nat → ℝ := fun i => ((slot a.pos i : ℝ) - (slot a.neg i : ℝ)) / (SCALE : ℝ)
        let B : Nat → ℝ := fun j => ((slot b.pos j : ℝ) - (slot b.neg j : ℝ)) / (SCALE : ℝ)
        have hprod_eq : evalPoly cfg.K a.pos a.neg z * evalPoly cfg.K b.pos b.neg z =
            ∑ p ∈ Finset.range (mNSlots cfg.K) ×ˢ Finset.range (mNSlots cfg.K),
              (A p.1 * B p.2) * (monVal cfg.K p.1 z * monVal cfg.K p.2 z) := by
          unfold evalPoly
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          dsimp only [A, B]; ring
        let R2 := Finset.range (mNSlots cfg.K) ×ˢ Finset.range (mNSlots cfg.K)
        let kept := R2.filter (fun p => p.1 + p.2 < mNSlots cfg.K)
        let dropped := R2.filter (fun p => ¬ p.1 + p.2 < mNSlots cfg.K)
        have hsplit_R2 :
            ∑ p ∈ R2, (A p.1 * B p.2) * (monVal cfg.K p.1 z * monVal cfg.K p.2 z) =
            (∑ p ∈ kept, (A p.1 * B p.2) * (monVal cfg.K p.1 z * monVal cfg.K p.2 z)) +
            (∑ p ∈ dropped, (A p.1 * B p.2) * (monVal cfg.K p.1 z * monVal cfg.K p.2 z)) :=
          (Finset.sum_filter_add_sum_filter_not R2 (fun p => p.1 + p.2 < mNSlots cfg.K) _).symm
        -- Show `kept` sum equals `evalPoly cfg.K c.1 c.2 z / 2^B_SHIFT`!
        have hkept_eq :
            ∑ p ∈ kept, (A p.1 * B p.2) * (monVal cfg.K p.1 z * monVal cfg.K p.2 z) =
              evalPoly cfg.K c.1 c.2 z / (2 : ℝ) ^ B_SHIFT := by
          have hfib : ∑ p ∈ kept, (A p.1 * B p.2) * (monVal cfg.K p.1 z * monVal cfg.K p.2 z) =
              ∑ s ∈ Finset.range (mNSlots cfg.K),
                ∑ p ∈ kept.filter (fun p => p.1 + p.2 = s),
                  (A p.1 * B p.2) * (monVal cfg.K p.1 z * monVal cfg.K p.2 z) := by
            symm
            refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
          rw [hfib]
          unfold evalPoly
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hslt := Finset.mem_range.mp hs
          have hterm_eq : ∑ p ∈ kept.filter (fun p => p.1 + p.2 = s),
                (A p.1 * B p.2) * (monVal cfg.K p.1 z * monVal cfg.K p.2 z) =
              (∑ p ∈ kept.filter (fun p => p.1 + p.2 = s), A p.1 * B p.2) * monVal cfg.K s z := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p hp => ?_
            have hps : p.1 + p.2 = s := (Finset.mem_filter.mp hp).2
            cases hvi : isValidSlot cfg.K p.1
            · simp [A, hvap p.1 hvi, hvan p.1 hvi]
            · cases hvj : isValidSlot cfg.K p.2
              · simp [B, hvbp p.2 hvj, hvbn p.2 hvj]
              · have hcl := valid_add_closed hvi hvj
                have hdeg : slotDeg cfg.K p.1 + slotDeg cfg.K p.2 ≤ cfg.K := by
                  by_contra hgt
                  have hge := hcl.2 (by omega)
                  omega
                rw [← hps, (hcl.1 hdeg).2.2.2.2 z]
          rw [hterm_eq]
          have hcoeff_eq : ∑ p ∈ kept.filter (fun p => p.1 + p.2 = s), A p.1 * B p.2 =
              ((slot c.1 s : ℝ) - (slot c.2 s : ℝ)) / (SCALE : ℝ) / (2 : ℝ) ^ B_SHIFT := by
            have hbij : ∑ p ∈ kept.filter (fun p => p.1 + p.2 = s), A p.1 * B p.2 =
                ∑ i ∈ Finset.range (s + 1), A i * B (s - i) := by
              symm
              refine Finset.sum_bij (fun i _ => (i, s - i)) ?_ ?_ ?_ ?_
              · intro i hi
                have := Finset.mem_range.mp hi
                simp only [kept, R2, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
                omega
              · intro i1 _ i2 _ heq; exact congrArg Prod.fst heq
              · intro p hp
                simp only [kept, R2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
                refine ⟨p.1, Finset.mem_range.mpr (by omega), Prod.ext rfl (by omega)⟩
              · intro _ _; rfl
            rw [hbij]
            have hc_diff : (slot c.1 s : ℝ) - (slot c.2 s : ℝ) =
                (slot pRaw s : ℝ) - (slot nRaw s : ℝ) := by
              rw [hc.2.2.1 s, hc.2.2.2 s]
              by_cases hle : slot nRaw s ≤ slot pRaw s
              · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_sub hle]; ring
              · have hge : slot pRaw s ≤ slot nRaw s := by omega
                rw [Nat.sub_eq_zero_of_le hge, Nat.cast_sub hge]; ring
            rw [hc_diff, hkar.2.2.2.2.1 s hslt, hkar.2.2.2.2.2 s hslt]
            rw [← scale_eq_two_pow]
            push_cast
            rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [A, B]; ring
          rw [hcoeff_eq]; ring
        -- Bound `|dropped|` by `radReal ((tailMag cfg.K a b + SCALE_SUB1) >>> B_SHIFT)`!
        have hdrop_bound :
            |∑ p ∈ dropped, (A p.1 * B p.2) * (monVal cfg.K p.1 z * monVal cfg.K p.2 z)| ≤
              radReal ((tailMag cfg.K a b + SCALE_SUB1) >>> B_SHIFT) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hstep : ∑ p ∈ dropped,
              |(A p.1 * B p.2) * (monVal cfg.K p.1 z * monVal cfg.K p.2 z)| ≤
              ∑ p ∈ dropped,
                (((slot a.pos p.1 : ℝ) + (slot a.neg p.1 : ℝ)) *
                 ((slot b.pos p.2 : ℝ) + (slot b.neg p.2 : ℝ))) / ((SCALE : ℝ) * (SCALE : ℝ)) := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [abs_mul, abs_mul, abs_mul]
            have hm1 := monVal_abs_le_one cfg.K p.1 hz
            have hm2 := monVal_abs_le_one cfg.K p.2 hz
            have hm12 : |monVal cfg.K p.1 z| * |monVal cfg.K p.2 z| ≤ 1 := by
              nlinarith only [hm1, hm2, abs_nonneg (monVal cfg.K p.1 z),
                abs_nonneg (monVal cfg.K p.2 z)]
            have hA : |A p.1| ≤ ((slot a.pos p.1 : ℝ) + (slot a.neg p.1 : ℝ)) / (SCALE : ℝ) := by
              dsimp only [A]; rw [abs_div, abs_of_pos scale_pos_swar]
              apply div_le_div_of_nonneg_right _ scale_pos_swar.le
              have hp0 : (0 : ℝ) ≤ (slot a.pos p.1 : ℝ) := Nat.cast_nonneg _
              have hn0 : (0 : ℝ) ≤ (slot a.neg p.1 : ℝ) := Nat.cast_nonneg _
              rw [abs_le]; constructor <;> linarith only [hp0, hn0]
            have hB : |B p.2| ≤ ((slot b.pos p.2 : ℝ) + (slot b.neg p.2 : ℝ)) / (SCALE : ℝ) := by
              dsimp only [B]; rw [abs_div, abs_of_pos scale_pos_swar]
              apply div_le_div_of_nonneg_right _ scale_pos_swar.le
              have hp0 : (0 : ℝ) ≤ (slot b.pos p.2 : ℝ) := Nat.cast_nonneg _
              have hn0 : (0 : ℝ) ≤ (slot b.neg p.2 : ℝ) := Nat.cast_nonneg _
              rw [abs_le]; constructor <;> linarith only [hp0, hn0]
            have hAB := mul_le_mul hA hB (abs_nonneg _) (by positivity)
            have hdiv : ((slot a.pos p.1 : ℝ) + (slot a.neg p.1 : ℝ)) / (SCALE : ℝ) *
                (((slot b.pos p.2 : ℝ) + (slot b.neg p.2 : ℝ)) / (SCALE : ℝ)) =
                (((slot a.pos p.1 : ℝ) + (slot a.neg p.1 : ℝ)) *
                 ((slot b.pos p.2 : ℝ) + (slot b.neg p.2 : ℝ))) / ((SCALE : ℝ) * (SCALE : ℝ)) := by
              ring
            rw [hdiv] at hAB
            have hnn : 0 ≤ |A p.1| * |B p.2| := by positivity
            nlinarith only [hAB, hm12, hnn, abs_nonneg (monVal cfg.K p.1 z),
              abs_nonneg (monVal cfg.K p.2 z)]
          refine hstep.trans ?_
          rw [← Finset.sum_div]
          -- Every nonzero term in `dropped` has valid `p.1, p.2` and `deg p.1 + deg p.2 > K`!
          have hnat_drop :
              ∑ p ∈ dropped, (slot a.pos p.1 + slot a.neg p.1) * (slot b.pos p.2 + slot b.neg p.2) ≤
                tailMag cfg.K a b := by
            have hsub : ∑ p ∈ dropped,
                  (slot a.pos p.1 + slot a.neg p.1) * (slot b.pos p.2 + slot b.neg p.2) ≤
                ∑ p ∈ R2.filter (fun p => cfg.K < slotDeg cfg.K p.1 + slotDeg cfg.K p.2),
                  (slot a.pos p.1 + slot a.neg p.1) * (slot b.pos p.2 + slot b.neg p.2) := by
              have h1' : ∑ p ∈ dropped,
                    (slot a.pos p.1 + slot a.neg p.1) * (slot b.pos p.2 + slot b.neg p.2) =
                  ∑ p ∈ dropped.filter (fun p => cfg.K < slotDeg cfg.K p.1 + slotDeg cfg.K p.2),
                    (slot a.pos p.1 + slot a.neg p.1) * (slot b.pos p.2 + slot b.neg p.2) := by
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnf => ?_
                simp only [Finset.mem_filter, not_and] at hnf
                have hle : slotDeg cfg.K p.1 + slotDeg cfg.K p.2 ≤ cfg.K := by
                  have := hnf hp; omega
                cases hvi : isValidSlot cfg.K p.1
                · rw [hvap p.1 hvi, hvan p.1 hvi]; simp
                · cases hvj : isValidSlot cfg.K p.2
                  · rw [hvbp p.2 hvj, hvbn p.2 hvj]; simp
                  · have hlt := ((valid_add_closed hvi hvj).1 hle).1
                    have hnot := (Finset.mem_filter.mp hp).2
                    exact absurd hlt hnot
              rw [h1']
              refine Finset.sum_le_sum_of_subset fun p hp => ?_
              simp only [dropped, Finset.mem_filter] at hp ⊢
              exact ⟨hp.1.1, hp.2⟩
            refine hsub.trans ?_
            -- Group by `(d1, d2)` using `sum_range_mul_nat`!
            have hgrp :
                ∑ p ∈ R2.filter (fun p => cfg.K < slotDeg cfg.K p.1 + slotDeg cfg.K p.2),
                  (slot a.pos p.1 + slot a.neg p.1) * (slot b.pos p.2 + slot b.neg p.2) =
                ∑ d1 ∈ Finset.range (cfg.K + 1),
                  ∑ d2 ∈ (Finset.range (cfg.K + 1)).filter (fun d2 => cfg.K < d1 + d2),
                    (degL1 cfg.K a.pos d1 + degL1 cfg.K a.neg d1) *
                    (degL1 cfg.K b.pos d2 + degL1 cfg.K b.neg d2) := by
              rw [Finset.sum_filter]
              dsimp only [R2]
              rw [Finset.sum_product]
              rw [sum_range_mul_nat (cfg.K + 1) (mStride cfg.K)]
              refine Finset.sum_congr rfl fun d1 _ => ?_
              simp_rw [sum_range_mul_nat (cfg.K + 1) (mStride cfg.K)]
              rw [Finset.sum_comm]
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun d2 _ => ?_
              have hdeg_eq (d u : Nat) (hu : u < mStride cfg.K) :
                  slotDeg cfg.K (d * mStride cfg.K + u) = d := by
                unfold slotDeg
                rw [Nat.mul_add_div (mStride_pos cfg.K), Nat.div_eq_of_lt hu, add_zero]
              by_cases hcond : cfg.K < d1 + d2
              · simp only [hcond, ↓reduceIte]
                have hinner : ∀ u1 ∈ Finset.range (mStride cfg.K),
                    ∑ u2 ∈ Finset.range (mStride cfg.K),
                      (if cfg.K < slotDeg cfg.K (d1 * mStride cfg.K + u1) +
                          slotDeg cfg.K (d2 * mStride cfg.K + u2) then
                        (slot a.pos (d1 * mStride cfg.K + u1) +
                          slot a.neg (d1 * mStride cfg.K + u1)) *
                        (slot b.pos (d2 * mStride cfg.K + u2) +
                          slot b.neg (d2 * mStride cfg.K + u2))
                      else 0) =
                    (slot a.pos (d1 * mStride cfg.K + u1) + slot a.neg (d1 * mStride cfg.K + u1)) *
                      (degL1 cfg.K b.pos d2 + degL1 cfg.K b.neg d2) := by
                  intro u1 hu1
                  have h1' : ∑ u2 ∈ Finset.range (mStride cfg.K),
                      (if cfg.K < slotDeg cfg.K (d1 * mStride cfg.K + u1) +
                          slotDeg cfg.K (d2 * mStride cfg.K + u2) then
                        (slot a.pos (d1 * mStride cfg.K + u1) +
                          slot a.neg (d1 * mStride cfg.K + u1)) *
                        (slot b.pos (d2 * mStride cfg.K + u2) +
                          slot b.neg (d2 * mStride cfg.K + u2))
                      else 0) =
                      ∑ u2 ∈ Finset.range (mStride cfg.K),
                        (slot a.pos (d1 * mStride cfg.K + u1) +
                          slot a.neg (d1 * mStride cfg.K + u1)) *
                        (slot b.pos (d2 * mStride cfg.K + u2) +
                          slot b.neg (d2 * mStride cfg.K + u2)) :=
                    Finset.sum_congr rfl fun u2 hu2 => by
                      rw [hdeg_eq d1 u1 (Finset.mem_range.mp hu1),
                        hdeg_eq d2 u2 (Finset.mem_range.mp hu2)]
                      simp [hcond]
                  rw [h1', ← Finset.mul_sum, Finset.sum_add_distrib]; rfl
                rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, Finset.sum_add_distrib]; rfl
              · simp only [hcond, ↓reduceIte]
                refine Finset.sum_eq_zero fun u1 hu1 => Finset.sum_eq_zero fun u2 hu2 => ?_
                rw [hdeg_eq d1 u1 (Finset.mem_range.mp hu1),
                  hdeg_eq d2 u2 (Finset.mem_range.mp hu2)]
                simp [hcond]
            rw [hgrp]
            have hle_deg : ∑ d1 ∈ Finset.range (cfg.K + 1),
                ∑ d2 ∈ (Finset.range (cfg.K + 1)).filter (fun d2 => cfg.K < d1 + d2),
                  (degL1 cfg.K a.pos d1 + degL1 cfg.K a.neg d1) *
                  (degL1 cfg.K b.pos d2 + degL1 cfg.K b.neg d2) ≤
                ∑ d1 ∈ Finset.range (cfg.K + 1),
                  ∑ d2 ∈ (Finset.range (cfg.K + 1)).filter (fun d2 => cfg.K < d1 + d2),
                    a.degM d1 * b.degM d2 :=
              Finset.sum_le_sum fun d1 hd1 => Finset.sum_le_sum fun d2 hd2 =>
                Nat.mul_le_mul (hda d1 (by have := Finset.mem_range.mp hd1; omega))
                  (hdb d2 (by have := Finset.mem_range.mp (Finset.mem_filter.mp hd2).1; omega))
            exact hle_deg.trans (tailMag_ge_sum hcfg.hK_ge hcfg.hK_le a b)
          have hR_drop : (∑ p ∈ dropped,
              ((slot a.pos p.1 : ℝ) + (slot a.neg p.1 : ℝ)) *
              ((slot b.pos p.2 : ℝ) + (slot b.neg p.2 : ℝ))) ≤ (tailMag cfg.K a b : ℝ) := by
            exact_mod_cast hnat_drop
          have hceil : (tailMag cfg.K a b : ℝ) / ((SCALE : ℝ) * (SCALE : ℝ)) ≤
              radReal ((tailMag cfg.K a b + SCALE_SUB1) >>> B_SHIFT) := by
            unfold radReal
            rw [Nat.shiftRight_eq_div_pow, ← scale_nat_eq_two_pow]
            rw [div_le_div_iff₀ (by positivity) scale_pos_swar]
            have hnat : tailMag cfg.K a b ≤
                ((tailMag cfg.K a b + SCALE_SUB1) / SCALE) * SCALE := by
              have hdm := Nat.div_add_mod (tailMag cfg.K a b + SCALE_SUB1) SCALE
              have hlt := Nat.mod_lt (tailMag cfg.K a b + SCALE_SUB1) (by norm_num [SCALE])
              have hs1 : SCALE_SUB1 = SCALE - 1 := by decide
              rw [Nat.mul_comm] at hdm; omega
            have hR : (tailMag cfg.K a b : ℝ) ≤
                (((tailMag cfg.K a b + SCALE_SUB1) / SCALE : Nat) : ℝ) * (SCALE : ℝ) := by
              exact_mod_cast hnat
            nlinarith only [hR, scale_pos_swar]
          exact (div_le_div_of_nonneg_right hR_drop (by positivity)).trans hceil
        -- Combine all 5 error terms!
        have hdisj_c : ∀ s, slot c.1 s = 0 ∨ slot c.2 s = 0 := fun s => by
          rw [hc.2.2.1 s, hc.2.2.2 s]; omega
        have hsh_err := (evalPoly_shift_err hcfg hsh_lt hcfg.hkeep_lt hmk_eq
          hc.1 hc.2.1 hvp_c hvn_c hz).1 hdisj_c
        have hPa_abs : |evalPoly cfg.K a.pos a.neg z| ≤ radReal a.l1Sum := by
          refine (evalPoly_abs_le cfg.K a.pos a.neg hz).trans ?_
          unfold radReal
          exact div_le_div_of_nonneg_right (by exact_mod_cast mem_l1_le hcfg ha h1.1)
            scale_pos_swar.le
        have hPb_abs : |evalPoly cfg.K b.pos b.neg z| ≤ radReal b.l1Sum := by
          refine (evalPoly_abs_le cfg.K b.pos b.neg hz).trans ?_
          unfold radReal
          exact div_le_div_of_nonneg_right (by exact_mod_cast mem_l1_le hcfg hb h1.2)
            scale_pos_swar.le
        have hea := hfa z hz; have heb := hfb z hz
        have he1 : |(fa z - evalPoly cfg.K a.pos a.neg z) * evalPoly cfg.K b.pos b.neg z| ≤
            radReal (rmulHi a.rad b.l1Sum) := by
          rw [abs_mul]
          exact (mul_le_mul hea hPb_abs (abs_nonneg _) (radReal_nonneg _)).trans
            (le_rmulHi a.rad b.l1Sum)
        have he2 : |evalPoly cfg.K a.pos a.neg z * (fb z - evalPoly cfg.K b.pos b.neg z)| ≤
            radReal (rmulHi b.rad a.l1Sum) := by
          rw [abs_mul, mul_comm]
          exact (mul_le_mul heb hPa_abs (abs_nonneg _) (radReal_nonneg _)).trans
            (le_rmulHi b.rad a.l1Sum)
        have he3 : |(fa z - evalPoly cfg.K a.pos a.neg z) *
            (fb z - evalPoly cfg.K b.pos b.neg z)| ≤ radReal (rmulHi a.rad b.rad) := by
          rw [abs_mul]
          exact (mul_le_mul hea heb (abs_nonneg _) (radReal_nonneg _)).trans
            (le_rmulHi a.rad b.rad)
        have hdecomp : fa z * fb z - evalPoly cfg.K pOut nOut z =
            ((fa z - evalPoly cfg.K a.pos a.neg z) * evalPoly cfg.K b.pos b.neg z +
             evalPoly cfg.K a.pos a.neg z * (fb z - evalPoly cfg.K b.pos b.neg z) +
             (fa z - evalPoly cfg.K a.pos a.neg z) * (fb z - evalPoly cfg.K b.pos b.neg z)) +
            ((∑ p ∈ dropped, (A p.1 * B p.2) * (monVal cfg.K p.1 z * monVal cfg.K p.2 z)) +
             (evalPoly cfg.K c.1 c.2 z / (2 : ℝ) ^ B_SHIFT - evalPoly cfg.K pOut nOut z)) := by
          have hPP : evalPoly cfg.K a.pos a.neg z * evalPoly cfg.K b.pos b.neg z =
              evalPoly cfg.K c.1 c.2 z / (2 : ℝ) ^ B_SHIFT +
              ∑ p ∈ dropped, (A p.1 * B p.2) * (monVal cfg.K p.1 z * monVal cfg.K p.2 z) := by
            rw [hprod_eq, hsplit_R2, hkept_eq]
          linarith only [hPP]
        rw [hdecomp]
        have ht0 := abs_add_le
          ((fa z - evalPoly cfg.K a.pos a.neg z) * evalPoly cfg.K b.pos b.neg z +
           evalPoly cfg.K a.pos a.neg z * (fb z - evalPoly cfg.K b.pos b.neg z) +
           (fa z - evalPoly cfg.K a.pos a.neg z) * (fb z - evalPoly cfg.K b.pos b.neg z))
          ((∑ p ∈ dropped, (A p.1 * B p.2) * (monVal cfg.K p.1 z * monVal cfg.K p.2 z)) +
           (evalPoly cfg.K c.1 c.2 z / (2 : ℝ) ^ B_SHIFT - evalPoly cfg.K pOut nOut z))
        have ht1 := abs_add_le
          ((fa z - evalPoly cfg.K a.pos a.neg z) * evalPoly cfg.K b.pos b.neg z +
           evalPoly cfg.K a.pos a.neg z * (fb z - evalPoly cfg.K b.pos b.neg z))
          ((fa z - evalPoly cfg.K a.pos a.neg z) * (fb z - evalPoly cfg.K b.pos b.neg z))
        have ht2 := abs_add_le
          ((fa z - evalPoly cfg.K a.pos a.neg z) * evalPoly cfg.K b.pos b.neg z)
          (evalPoly cfg.K a.pos a.neg z * (fb z - evalPoly cfg.K b.pos b.neg z))
        have ht3 := abs_add_le
          (∑ p ∈ dropped, (A p.1 * B p.2) * (monVal cfg.K p.1 z * monVal cfg.K p.2 z))
          (evalPoly cfg.K c.1 c.2 z / (2 : ℝ) ^ B_SHIFT - evalPoly cfg.K pOut nOut z)
        rw [radReal_add, radReal_add, radReal_add, radReal_add]
        linarith only [ht0, ht1, ht2, ht3, he1, he2, he3, hdrop_bound, hsh_err]
    · simp [hcap_ok, SwarTM.top] at hok
  · simp [h1, SwarTM.top] at hok

lemma SwarTM.sq_sound {cfg : SwarCfg} (hcfg : cfg.Valid) {a : SwarTM} {f : (Fin 5 → ℝ) → ℝ}
    (ha : a.Mem cfg f) : (a.sq cfg).Mem cfg (fun z => f z ^ 2) := by
  have h := SwarTM.mul_sound hcfg ha ha
  have hfun : (fun z => f z * f z) = (fun z => f z ^ 2) := funext fun z => (sq (f z)).symm
  rwa [← hfun]

/-! #### 4.5 Concave Secant `sqrtSecant` Minorant (Zero `mul`s, Valid Down to `0`) -/

/-- Concave secant lower-bound `SwarTM` for `√f` (zero `mul`s, valid down to `a = 0`). -/
def SwarTM.sqrtSecantAux (cfg : SwarCfg) (t : SwarTM) (aNat : Nat)
    (ra rb : Nat × Nat × Bool) : SwarTM :=
  if ra.2.2 && rb.2.2 then
    let saLo := ra.1
    let den := ra.2.1 + rb.2.1
    if den.beq 0 then SwarTM.top
    else
      let slopeLo := rdivLo SCALE den
      (SwarTM.const (BIAS + saLo)).add cfg
        ((t.sub cfg (SwarTM.const (BIAS + aNat))).scale cfg (BIAS + slopeLo))
  else SwarTM.top

def SwarTM.sqrtSecant (cfg : SwarCfg) (t : SwarTM) : SwarTM :=
  let I := t.bound cfg
  if I.ok && (BIAS + 1).ble I.hi then
    let aNat := if BIAS.ble I.lo then I.lo - BIAS else 0
    let bNat := I.hi - BIAS
    SwarTM.sqrtSecantAux cfg t aNat (rsqrtLoHi aNat) (rsqrtLoHi bNat)
  else SwarTM.top

lemma SwarTM.sqrtSecant_sound {cfg : SwarCfg} (hcfg : cfg.Valid) {t : SwarTM}
    {f : (Fin 5 → ℝ) → ℝ} (ht : t.Mem cfg f) (hf0 : ∀ z, (∀ i, |z i| ≤ 1) → 0 ≤ f z) :
    ∃ g : (Fin 5 → ℝ) → ℝ,
      (t.sqrtSecant cfg).Mem cfg g ∧
      ∀ z : Fin 5 → ℝ, (∀ i, |z i| ≤ 1) → 0 ≤ g z ∧ g z ≤ Real.sqrt (f z) := by
  let I := t.bound cfg
  by_cases h1 : (I.ok && (BIAS + 1).ble I.hi) = true
  · simp only [Bool.and_eq_true, Nat.ble_eq] at h1
    let aNat := if BIAS.ble I.lo then I.lo - BIAS else 0
    let bNat := I.hi - BIAS
    cases hra : rsqrtLoHi aNat with
    | mk saLo r1 =>
      cases r1 with
      | mk saHi ok1 =>
        cases hrb : rsqrtLoHi bNat with
        | mk sbLo r2 =>
          cases r2 with
          | mk sbHi ok2 =>
            by_cases hoks : (ok1 && ok2) = true ∧ ¬ (saHi + sbHi).beq 0 = true
            · simp only [Bool.and_eq_true, Nat.beq_eq] at hoks
              rcases hoks with ⟨⟨rfl, rfl⟩, hden0⟩
              have hden_pos : 0 < saHi + sbHi := Nat.pos_of_ne_zero hden0
              let slopeLo := rdivLo SCALE (saHi + sbHi)
              refine ⟨fun z => toReal (BIAS + saLo) +
                  toReal (BIAS + slopeLo) * (f z - toReal (BIAS + aNat)), ?_, ?_⟩
              · unfold SwarTM.sqrtSecant
                change (if I.ok && (BIAS + 1).ble I.hi then
                  SwarTM.sqrtSecantAux cfg t aNat (rsqrtLoHi aNat) (rsqrtLoHi bNat)
                  else SwarTM.top).Mem cfg _
                have h1b : (I.ok && (BIAS + 1).ble I.hi) = true := by
                  simp [h1.1, Nat.ble_eq.mpr h1.2]
                simp only [h1b, ↓reduceIte, hra, hrb, SwarTM.sqrtSecantAux, Bool.and_self,
                  show (saHi + sbHi).beq 0 = false by
                    cases h : (saHi + sbHi).beq 0
                    · rfl
                    · exact absurd (Nat.beq_eq.mp h) hden0,
                  Bool.false_eq_true]
                exact SwarTM.add_sound hcfg (SwarTM.const_sound hcfg (BIAS + saLo))
                  (SwarTM.scale_sound hcfg
                    (SwarTM.sub_sound hcfg ht (SwarTM.const_sound hcfg (BIAS + aNat)))
                    (BIAS + slopeLo))
              · intro z hz
                rcases SwarTM.bound_sound hcfg ht hz h1.1 with ⟨_, _, hIlo, hIhi⟩
                have ha_le : radReal aNat ≤ f z := by
                  dsimp only [aNat]
                  split_ifs with hge
                  · have hge' : BIAS ≤ I.lo := Nat.ble_eq.mp hge
                    have heq : radReal (I.lo - BIAS) = toReal I.lo := by
                      rw [toReal, radReal, Nat.cast_sub hge']
                    rw [heq]; exact hIlo
                  · rw [radReal_zero]; exact hf0 z hz
                have hb_ge : f z ≤ radReal bNat := by
                  have heq : radReal bNat = toReal I.hi := by
                    rw [toReal, radReal, Nat.cast_sub (by omega : BIAS ≤ I.hi)]
                  rw [heq]; exact hIhi
                have hb_pos : 0 < radReal bNat := by
                  unfold radReal
                  have : 0 < bNat := by dsimp only [bNat]; omega
                  positivity
                have hsec := sqrt_secant_le (radReal_nonneg aNat) ha_le hb_ge hb_pos
                have hsa := rsqrtLoHi_sound hra
                have hsb := rsqrtLoHi_sound hrb
                have hdiv := (rdivLo_le_and_le_rdivHi (x := SCALE) hden_pos).1
                have hradS : radReal SCALE = 1 := by
                  unfold radReal; field_simp [scale_pos_swar.ne']
                rw [hradS] at hdiv
                have hden_le : Real.sqrt (radReal aNat) + Real.sqrt (radReal bNat) ≤
                    radReal (saHi + sbHi) := by
                  rw [radReal_add]; linarith only [hsa.2, hsb.2]
                have hden_posR : 0 < Real.sqrt (radReal aNat) + Real.sqrt (radReal bNat) := by
                  have : 0 < Real.sqrt (radReal bNat) := Real.sqrt_pos.2 hb_pos
                  linarith only [this, Real.sqrt_nonneg (radReal aNat)]
                have hslope_le : radReal slopeLo ≤
                    1 / (Real.sqrt (radReal aNat) + Real.sqrt (radReal bNat)) :=
                  hdiv.trans (one_div_le_one_div_of_le hden_posR hden_le)
                rw [toReal_bias_add, toReal_bias_add, toReal_bias_add]
                have hfa : 0 ≤ f z - radReal aNat := sub_nonneg.mpr ha_le
                refine ⟨add_nonneg (radReal_nonneg saLo)
                  (mul_nonneg (radReal_nonneg slopeLo) hfa), ?_⟩
                have hterm : radReal slopeLo * (f z - radReal aNat) ≤
                    (f z - radReal aNat) /
                      (Real.sqrt (radReal aNat) + Real.sqrt (radReal bNat)) := by
                  have h1' := mul_le_mul_of_nonneg_right hslope_le hfa
                  simpa only [one_div_mul_eq_div] using h1'
                linarith only [hsa.1, hterm, hsec.2]
            · refine ⟨fun z => Real.sqrt (f z), ?_, fun z _ => ⟨Real.sqrt_nonneg _, le_rfl⟩⟩
              unfold SwarTM.sqrtSecant
              change (if I.ok && (BIAS + 1).ble I.hi then
                SwarTM.sqrtSecantAux cfg t aNat (rsqrtLoHi aNat) (rsqrtLoHi bNat)
                else SwarTM.top).Mem cfg _
              have h1b : (I.ok && (BIAS + 1).ble I.hi) = true := by
                simp [h1.1, Nat.ble_eq.mpr h1.2]
              simp only [h1b, ↓reduceIte, hra, hrb, SwarTM.sqrtSecantAux]
              by_cases hok12 : (ok1 && ok2) = true
              · simp only [hok12, ↓reduceIte]
                have hbeq : (saHi + sbHi).beq 0 = true := by
                  by_contra hne; exact hoks ⟨hok12, hne⟩
                simp only [hbeq, ↓reduceIte]; exact SwarTM.top_sound cfg _
              · simp only [hok12, Bool.false_eq_true, ↓reduceIte]; exact SwarTM.top_sound cfg _
  · refine ⟨fun z => Real.sqrt (f z), ?_, fun z _ => ⟨Real.sqrt_nonneg _, le_rfl⟩⟩
    unfold SwarTM.sqrtSecant
    change (if I.ok && (BIAS + 1).ble I.hi then _ else SwarTM.top).Mem cfg _
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    exact SwarTM.top_sound cfg _

/-! #### 4.6 Taylor Composition (`inv`, `invCube`, `sqrtExact`, `sqrtSafe`) for `K = 2, 3, 4` -/

/-- Exact offset-binary constants for `invCube` and `sqrt` Taylor coefficients. -/
private abbrev C_THREE : Nat := BIAS + 3 * SCALE
private abbrev C_SIX : Nat := BIAS + 6 * SCALE
private abbrev C_TEN : Nat := BIAS + 10 * SCALE
private abbrev C_FIFTEEN : Nat := BIAS + 15 * SCALE
private abbrev C_HALF : Nat := BIAS + (SCALE >>> 1)
private abbrev C_EIGHTH : Nat := BIAS + (SCALE >>> 3)
private abbrev C_SIXTEENTH : Nat := BIAS + (SCALE >>> 4)
private abbrev C_FIVE_128 : Nat := BIAS + 5 * (SCALE >>> 7)

private lemma toReal_C_THREE : toReal C_THREE = 3 := by
  unfold toReal C_THREE; norm_num [BIAS, SCALE]

private lemma toReal_C_SIX : toReal C_SIX = 6 := by
  unfold toReal C_SIX; norm_num [BIAS, SCALE]

private lemma toReal_C_TEN : toReal C_TEN = 10 := by
  unfold toReal C_TEN; norm_num [BIAS, SCALE]

private lemma toReal_C_FIFTEEN : toReal C_FIFTEEN = 15 := by
  unfold toReal C_FIFTEEN; norm_num [BIAS, SCALE]

private lemma toReal_C_HALF : toReal C_HALF = 1 / 2 := by
  unfold toReal C_HALF; norm_num [BIAS, SCALE]

private lemma toReal_C_EIGHTH : toReal C_EIGHTH = 1 / 8 := by
  unfold toReal C_EIGHTH; norm_num [BIAS, SCALE]

private lemma toReal_C_SIXTEENTH : toReal C_SIXTEENTH = 1 / 16 := by
  unfold toReal C_SIXTEENTH; norm_num [BIAS, SCALE]

private lemma toReal_C_FIVE_128 : toReal C_FIVE_128 = 5 / 128 := by
  unfold toReal C_FIVE_128; norm_num [BIAS, SCALE]

/-- Degree-2 Taylor composition `c0 + c1*(t - m) + c2*(t - m)^2 + rem`. -/
def SwarTM.compT2 (cfg : SwarCfg) (t : SwarTM) (m : Nat) (c0 c1 c2 rem : MIv) : SwarTM :=
  let d := t.sub cfg (SwarTM.const m)
  let d2 := d.sq cfg
  let p := ((SwarTM.fromIv c0).add cfg (d.mulIv cfg c1)).add cfg (d2.mulIv cfg c2)
  p.addIv cfg rem

/-- Degree-3 Taylor composition `c0 + c1*d + c2*d^2 + c3*d^3 + rem`. -/
def SwarTM.compT3 (cfg : SwarCfg) (t : SwarTM) (m : Nat) (c0 c1 c2 c3 rem : MIv) : SwarTM :=
  let d := t.sub cfg (SwarTM.const m)
  let d2 := d.sq cfg
  let d3 := d2.mul cfg d
  let p := (((SwarTM.fromIv c0).add cfg (d.mulIv cfg c1)).add cfg (d2.mulIv cfg c2)).add cfg
    (d3.mulIv cfg c3)
  p.addIv cfg rem

/-- Degree-4 Taylor composition `c0 + c1*d + c2*d^2 + c3*d^3 + c4*d^4 + rem`. -/
def SwarTM.compT4 (cfg : SwarCfg) (t : SwarTM) (m : Nat) (c0 c1 c2 c3 c4 rem : MIv) : SwarTM :=
  let d := t.sub cfg (SwarTM.const m)
  let d2 := d.sq cfg
  let d3 := d2.mul cfg d
  let d4 := d2.sq cfg
  let p := ((((SwarTM.fromIv c0).add cfg (d.mulIv cfg c1)).add cfg (d2.mulIv cfg c2)).add cfg
    (d3.mulIv cfg c3)).add cfg (d4.mulIv cfg c4)
  p.addIv cfg rem

private lemma compT2_sound {cfg : SwarCfg} (hcfg : cfg.Valid) {t : SwarTM} {f : (Fin 5 → ℝ) → ℝ}
    {m : Nat} {c0 c1 c2 rem : MIv} {k0 k1 k2 : ℝ} {h : ℝ → ℝ}
    (ht : t.Mem cfg f)
    (h0 : c0.Mem k0) (h1 : c1.Mem k1) (h2 : c2.Mem k2)
    (hrem : ∀ z : Fin 5 → ℝ, (∀ i, |z i| ≤ 1) →
      rem.Mem (h (f z) - (k0 + k1 * (f z - toReal m) + k2 * (f z - toReal m) ^ 2))) :
    (t.compT2 cfg m c0 c1 c2 rem).Mem cfg (fun z => h (f z)) := by
  intro hok
  let d := t.sub cfg (SwarTM.const m)
  let d2 := d.sq cfg
  let p := ((SwarTM.fromIv c0).add cfg (d.mulIv cfg c1)).add cfg (d2.mulIv cfg c2)
  have hd : d.Mem cfg (fun z => f z - toReal m) :=
    SwarTM.sub_sound hcfg ht (SwarTM.const_sound hcfg m)
  have hd2 : d2.Mem cfg (fun z => (f z - toReal m) ^ 2) := SwarTM.sq_sound hcfg hd
  have hp : p.Mem cfg (fun z => k0 + k1 * (f z - toReal m) + k2 * (f z - toReal m) ^ 2) :=
    SwarTM.add_sound hcfg
      (SwarTM.add_sound hcfg (SwarTM.fromIv_sound hcfg h0) (SwarTM.mulIv_sound hcfg hd h1))
      (SwarTM.mulIv_sound hcfg hd2 h2)
  have hmem_z : ∀ z : Fin 5 → ℝ, (∀ i, |z i| ≤ 1) →
      (p.addIv cfg rem).Mem cfg (fun w =>
        (k0 + k1 * (f w - toReal m) + k2 * (f w - toReal m) ^ 2) +
        (h (f z) - (k0 + k1 * (f z - toReal m) + k2 * (f z - toReal m) ^ 2))) :=
    fun z hz => SwarTM.addIv_sound hcfg hp (hrem z hz)
  have hbase := hmem_z (fun _ => 0) (fun _ => by norm_num) hok
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1, hbase.2.2.2.2.2.1,
    fun z hz => ?_⟩
  have hz' := (hmem_z z hz hok).2.2.2.2.2.2 z hz
  have hid : (k0 + k1 * (f z - toReal m) + k2 * (f z - toReal m) ^ 2) +
      (h (f z) - (k0 + k1 * (f z - toReal m) + k2 * (f z - toReal m) ^ 2)) = h (f z) := by ring
  simpa only [hid] using hz'

private lemma compT3_sound {cfg : SwarCfg} (hcfg : cfg.Valid) {t : SwarTM} {f : (Fin 5 → ℝ) → ℝ}
    {m : Nat} {c0 c1 c2 c3 rem : MIv} {k0 k1 k2 k3 : ℝ} {h : ℝ → ℝ}
    (ht : t.Mem cfg f)
    (h0 : c0.Mem k0) (h1 : c1.Mem k1) (h2 : c2.Mem k2) (h3 : c3.Mem k3)
    (hrem : ∀ z : Fin 5 → ℝ, (∀ i, |z i| ≤ 1) →
      rem.Mem (h (f z) - (k0 + k1 * (f z - toReal m) + k2 * (f z - toReal m) ^ 2 +
        k3 * (f z - toReal m) ^ 3))) :
    (t.compT3 cfg m c0 c1 c2 c3 rem).Mem cfg (fun z => h (f z)) := by
  intro hok
  let d := t.sub cfg (SwarTM.const m)
  let d2 := d.sq cfg
  let d3 := d2.mul cfg d
  let p := (((SwarTM.fromIv c0).add cfg (d.mulIv cfg c1)).add cfg (d2.mulIv cfg c2)).add cfg
    (d3.mulIv cfg c3)
  have hd : d.Mem cfg (fun z => f z - toReal m) :=
    SwarTM.sub_sound hcfg ht (SwarTM.const_sound hcfg m)
  have hd2 : d2.Mem cfg (fun z => (f z - toReal m) ^ 2) := SwarTM.sq_sound hcfg hd
  have hd3 : d3.Mem cfg (fun z => (f z - toReal m) ^ 3) := by
    have hmul := SwarTM.mul_sound hcfg hd2 hd
    have hfun : (fun z => (f z - toReal m) ^ 2 * (f z - toReal m)) =
        (fun z => (f z - toReal m) ^ 3) := funext fun z => by ring
    rwa [← hfun]
  have hp : p.Mem cfg (fun z => k0 + k1 * (f z - toReal m) + k2 * (f z - toReal m) ^ 2 +
      k3 * (f z - toReal m) ^ 3) :=
    SwarTM.add_sound hcfg
      (SwarTM.add_sound hcfg
        (SwarTM.add_sound hcfg (SwarTM.fromIv_sound hcfg h0) (SwarTM.mulIv_sound hcfg hd h1))
        (SwarTM.mulIv_sound hcfg hd2 h2))
      (SwarTM.mulIv_sound hcfg hd3 h3)
  have hmem_z : ∀ z : Fin 5 → ℝ, (∀ i, |z i| ≤ 1) →
      (p.addIv cfg rem).Mem cfg (fun w =>
        (k0 + k1 * (f w - toReal m) + k2 * (f w - toReal m) ^ 2 + k3 * (f w - toReal m) ^ 3) +
        (h (f z) - (k0 + k1 * (f z - toReal m) + k2 * (f z - toReal m) ^ 2 +
          k3 * (f z - toReal m) ^ 3))) :=
    fun z hz => SwarTM.addIv_sound hcfg hp (hrem z hz)
  have hbase := hmem_z (fun _ => 0) (fun _ => by norm_num) hok
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1, hbase.2.2.2.2.2.1,
    fun z hz => ?_⟩
  have hz' := (hmem_z z hz hok).2.2.2.2.2.2 z hz
  have hid : (k0 + k1 * (f z - toReal m) + k2 * (f z - toReal m) ^ 2 +
      k3 * (f z - toReal m) ^ 3) +
      (h (f z) - (k0 + k1 * (f z - toReal m) + k2 * (f z - toReal m) ^ 2 +
        k3 * (f z - toReal m) ^ 3)) = h (f z) := by ring
  simpa only [hid] using hz'

private lemma compT4_sound {cfg : SwarCfg} (hcfg : cfg.Valid) {t : SwarTM} {f : (Fin 5 → ℝ) → ℝ}
    {m : Nat} {c0 c1 c2 c3 c4 rem : MIv} {k0 k1 k2 k3 k4 : ℝ} {h : ℝ → ℝ}
    (ht : t.Mem cfg f)
    (h0 : c0.Mem k0) (h1 : c1.Mem k1) (h2 : c2.Mem k2) (h3 : c3.Mem k3) (h4 : c4.Mem k4)
    (hrem : ∀ z : Fin 5 → ℝ, (∀ i, |z i| ≤ 1) →
      rem.Mem (h (f z) - (k0 + k1 * (f z - toReal m) + k2 * (f z - toReal m) ^ 2 +
        k3 * (f z - toReal m) ^ 3 + k4 * (f z - toReal m) ^ 4))) :
    (t.compT4 cfg m c0 c1 c2 c3 c4 rem).Mem cfg (fun z => h (f z)) := by
  intro hok
  let d := t.sub cfg (SwarTM.const m)
  let d2 := d.sq cfg
  let d3 := d2.mul cfg d
  let d4 := d2.sq cfg
  let p := ((((SwarTM.fromIv c0).add cfg (d.mulIv cfg c1)).add cfg (d2.mulIv cfg c2)).add cfg
    (d3.mulIv cfg c3)).add cfg (d4.mulIv cfg c4)
  have hd : d.Mem cfg (fun z => f z - toReal m) :=
    SwarTM.sub_sound hcfg ht (SwarTM.const_sound hcfg m)
  have hd2 : d2.Mem cfg (fun z => (f z - toReal m) ^ 2) := SwarTM.sq_sound hcfg hd
  have hd3 : d3.Mem cfg (fun z => (f z - toReal m) ^ 3) := by
    have hmul := SwarTM.mul_sound hcfg hd2 hd
    have hfun : (fun z => (f z - toReal m) ^ 2 * (f z - toReal m)) =
        (fun z => (f z - toReal m) ^ 3) := funext fun z => by ring
    rwa [← hfun]
  have hd4 : d4.Mem cfg (fun z => (f z - toReal m) ^ 4) := by
    have hsq := SwarTM.sq_sound hcfg hd2
    have hfun : (fun z => ((f z - toReal m) ^ 2) ^ 2) =
        (fun z => (f z - toReal m) ^ 4) := funext fun z => by ring
    rwa [← hfun]
  have hp : p.Mem cfg (fun z => k0 + k1 * (f z - toReal m) + k2 * (f z - toReal m) ^ 2 +
      k3 * (f z - toReal m) ^ 3 + k4 * (f z - toReal m) ^ 4) :=
    SwarTM.add_sound hcfg
      (SwarTM.add_sound hcfg
        (SwarTM.add_sound hcfg
          (SwarTM.add_sound hcfg (SwarTM.fromIv_sound hcfg h0) (SwarTM.mulIv_sound hcfg hd h1))
          (SwarTM.mulIv_sound hcfg hd2 h2))
        (SwarTM.mulIv_sound hcfg hd3 h3))
      (SwarTM.mulIv_sound hcfg hd4 h4)
  have hmem_z : ∀ z : Fin 5 → ℝ, (∀ i, |z i| ≤ 1) →
      (p.addIv cfg rem).Mem cfg (fun w =>
        (k0 + k1 * (f w - toReal m) + k2 * (f w - toReal m) ^ 2 + k3 * (f w - toReal m) ^ 3 +
          k4 * (f w - toReal m) ^ 4) +
        (h (f z) - (k0 + k1 * (f z - toReal m) + k2 * (f z - toReal m) ^ 2 +
          k3 * (f z - toReal m) ^ 3 + k4 * (f z - toReal m) ^ 4))) :=
    fun z hz => SwarTM.addIv_sound hcfg hp (hrem z hz)
  have hbase := hmem_z (fun _ => 0) (fun _ => by norm_num) hok
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1, hbase.2.2.2.2.2.1,
    fun z hz => ?_⟩
  have hz' := (hmem_z z hz hok).2.2.2.2.2.2 z hz
  have hid : (k0 + k1 * (f z - toReal m) + k2 * (f z - toReal m) ^ 2 +
      k3 * (f z - toReal m) ^ 3 + k4 * (f z - toReal m) ^ 4) +
      (h (f z) - (k0 + k1 * (f z - toReal m) + k2 * (f z - toReal m) ^ 2 +
        k3 * (f z - toReal m) ^ 3 + k4 * (f z - toReal m) ^ 4)) = h (f z) := by ring
  simpa only [hid] using hz'

private lemma mid_between {a b : Nat} (hle : a ≤ b) :
    toReal a ≤ toReal ((a + b) >>> 1) ∧ toReal ((a + b) >>> 1) ≤ toReal b := by
  have hshr : (a + b) >>> 1 = (a + b) / 2 := Nat.shiftRight_eq_div_pow _ 1
  rw [hshr]
  exact ⟨toReal_mono (by omega), toReal_mono (by omega)⟩

/-- Exact degree-`K` (`K = 2, 3, 4`) SWAR reciprocal `t⁻¹` on strictly positive `SwarTM`. -/
def SwarTM.inv (cfg : SwarCfg) (t : SwarTM) : SwarTM :=
  let I := t.bound cfg
  if I.isPos && I.lo.ble I.hi then
    let m := (I.lo + I.hi) >>> 1
    let im := MIv.const m
    let ia := MIv.const I.lo
    let ib := MIv.const I.hi
    let da := ia.sub im
    let db := ib.sub im
    let u := im.inv
    let u2 := u.sq
    let u3 := u2.mul u
    let c0 := u
    let c1 := u2.neg
    let c2 := u3
    if cfg.K.beq 2 then
      let eval (dx : MIv) := (c0.add (c1.mul dx)).add (c2.mul dx.sq)
      let rem := (ib.inv.sub (eval db)).join (ia.inv.sub (eval da))
      t.compT2 cfg m c0 c1 c2 rem
    else
      let u4 := u2.sq
      let c3 := u4.neg
      if cfg.K.beq 3 then
        let eval (dx : MIv) :=
          ((c0.add (c1.mul dx)).add (c2.mul dx.sq)).add (c3.mul (dx.sq.mul dx))
        let rem := (MIv.const ZERO).join ((ia.inv.sub (eval da)).join (ib.inv.sub (eval db)))
        t.compT3 cfg m c0 c1 c2 c3 rem
      else if cfg.K.beq 4 then
        let u5 := u4.mul u
        let c4 := u5
        let eval (dx : MIv) :=
          (((c0.add (c1.mul dx)).add (c2.mul dx.sq)).add (c3.mul (dx.sq.mul dx))).add
            (c4.mul dx.sq.sq)
        let rem := (ib.inv.sub (eval db)).join (ia.inv.sub (eval da))
        t.compT4 cfg m c0 c1 c2 c3 c4 rem
      else SwarTM.top
  else SwarTM.top

lemma SwarTM.inv_sound {cfg : SwarCfg} (hcfg : cfg.Valid) {t : SwarTM} {f : (Fin 5 → ℝ) → ℝ}
    (ht : t.Mem cfg f) : (t.inv cfg).Mem cfg (fun z => (f z)⁻¹) := by
  let I := t.bound cfg
  unfold SwarTM.inv
  change (if I.isPos && I.lo.ble I.hi then _ else SwarTM.top).Mem cfg _
  by_cases h1 : (I.isPos && I.lo.ble I.hi) = true
  · simp only [h1, ↓reduceIte]
    simp only [Bool.and_eq_true, MIv.isPos, Nat.ble_eq] at h1
    rcases h1 with ⟨⟨hIok, hIpos⟩, hle⟩
    let m := (I.lo + I.hi) >>> 1
    let aR := toReal I.lo; let bR := toReal I.hi; let mR := toReal m
    have ha_pos : 0 < aR := by
      have h0 : toReal ZERO < toReal I.lo := toReal_lt_toReal (by change BIAS < I.lo; omega)
      rwa [toReal_zero] at h0
    have ⟨ham, hmb⟩ := mid_between hle
    have hm_pos : 0 < mR := lt_of_lt_of_le ha_pos ham
    have hm_ne : mR ≠ 0 := hm_pos.ne'
    let im := MIv.const m; let ia := MIv.const I.lo; let ib := MIv.const I.hi
    let da := ia.sub im; let db := ib.sub im
    let u := im.inv; let u2 := u.sq; let u3 := u2.mul u
    have him : im.Mem mR := MIv.const_sound m
    have hia : ia.Mem aR := MIv.const_sound I.lo
    have hib : ib.Mem bR := MIv.const_sound I.hi
    have hda : da.Mem (aR - mR) := MIv.sub_sound hia him
    have hdb : db.Mem (bR - mR) := MIv.sub_sound hib him
    have hu : u.Mem (mR⁻¹) := MIv.inv_sound him
    have hu2 : u2.Mem (mR⁻¹ ^ 2) := MIv.sq_sound hu
    have hu3 : u3.Mem (mR⁻¹ ^ 3) := by
      have h := MIv.mul_sound hu2 hu; rwa [← pow_succ] at h
    have hc1 : u2.neg.Mem (-(mR⁻¹ ^ 2)) := MIv.neg_sound hu2
    by_cases hK2 : cfg.K.beq 2 = true
    · simp only [hK2, ↓reduceIte]
      have hpoly (x : ℝ) : mR⁻¹ + -(mR⁻¹ ^ 2) * (x - mR) + mR⁻¹ ^ 3 * (x - mR) ^ 2 = invT2 mR x := by
        unfold invT2; field_simp [hm_ne]; ring
      have hev (I' : MIv) (x : ℝ) (hI' : I'.Mem (x - mR)) :
          ((u.add (u2.neg.mul I')).add (u3.mul I'.sq)).Mem (invT2 mR x) := by
        rw [← hpoly x]
        exact MIv.add_sound (MIv.add_sound hu (MIv.mul_sound hc1 hI'))
          (MIv.mul_sound hu3 (MIv.sq_sound hI'))
      refine compT2_sound hcfg ht hu hc1 hu3 fun z hz => ?_
      rcases SwarTM.bound_sound hcfg ht hz hIok with ⟨_, _, hat, htb⟩
      rw [hpoly (f z)]
      have hbnd := inv_sub_invT2_bounds ha_pos ham hmb hat htb
      exact MIv.join_sound_between
        (MIv.sub_sound (MIv.inv_sound hib) (hev db bR hdb))
        (MIv.sub_sound (MIv.inv_sound hia) (hev da aR hda))
        hbnd.1 hbnd.2
    · simp only [hK2, Bool.false_eq_true, ↓reduceIte]
      let u4 := u2.sq
      have hu4 : u4.Mem (mR⁻¹ ^ 4) := by
        have h := MIv.sq_sound hu2
        have hp : (mR⁻¹ ^ 2) ^ 2 = mR⁻¹ ^ 4 := by ring
        rwa [hp] at h
      have hc3 : u4.neg.Mem (-(mR⁻¹ ^ 4)) := MIv.neg_sound hu4
      by_cases hK3 : cfg.K.beq 3 = true
      · simp only [hK3, ↓reduceIte]
        have hpoly (x : ℝ) : mR⁻¹ + -(mR⁻¹ ^ 2) * (x - mR) + mR⁻¹ ^ 3 * (x - mR) ^ 2 +
            -(mR⁻¹ ^ 4) * (x - mR) ^ 3 = invT3 mR x := by
          unfold invT3; field_simp [hm_ne]; ring
        have hev (I' : MIv) (x : ℝ) (hI' : I'.Mem (x - mR)) :
            (((u.add (u2.neg.mul I')).add (u3.mul I'.sq)).add
              (u4.neg.mul (I'.sq.mul I'))).Mem (invT3 mR x) := by
          rw [← hpoly x]
          have h3 : (I'.sq.mul I').Mem ((x - mR) ^ 3) := by
            have h := MIv.mul_sound (MIv.sq_sound hI') hI'; rwa [← pow_succ] at h
          exact MIv.add_sound
            (MIv.add_sound (MIv.add_sound hu (MIv.mul_sound hc1 hI'))
              (MIv.mul_sound hu3 (MIv.sq_sound hI')))
            (MIv.mul_sound hc3 h3)
        refine compT3_sound hcfg ht hu hc1 hu3 hc3 fun z hz => ?_
        rcases SwarTM.bound_sound hcfg ht hz hIok with ⟨_, _, hat, htb⟩
        rw [hpoly (f z)]
        have hbnd := inv_sub_invT3_bounds ha_pos ham hmb hat htb
        have h0 : (MIv.const ZERO).Mem (0 : ℝ) := by rw [← toReal_zero]; exact MIv.const_sound ZERO
        have hmax : ((ia.inv.sub (((u.add (u2.neg.mul da)).add (u3.mul da.sq)).add
              (u4.neg.mul (da.sq.mul da)))).join
            (ib.inv.sub (((u.add (u2.neg.mul db)).add (u3.mul db.sq)).add
              (u4.neg.mul (db.sq.mul db))))).Mem
            (max (aR⁻¹ - invT3 mR aR) (bR⁻¹ - invT3 mR bR)) := by
          rcases le_total (aR⁻¹ - invT3 mR aR) (bR⁻¹ - invT3 mR bR) with hle' | hle'
          · rw [max_eq_right hle']
            exact MIv.join_sound_right (MIv.sub_sound (MIv.inv_sound hib) (hev db bR hdb))
          · rw [max_eq_left hle']
            exact MIv.join_sound_left (MIv.sub_sound (MIv.inv_sound hia) (hev da aR hda))
        exact MIv.join_sound_between h0 hmax hbnd.1 hbnd.2
      · simp only [hK3, Bool.false_eq_true, ↓reduceIte]
        by_cases hK4 : cfg.K.beq 4 = true
        · simp only [hK4, ↓reduceIte]
          let u5 := u4.mul u
          have hu5 : u5.Mem (mR⁻¹ ^ 5) := by
            have h := MIv.mul_sound hu4 hu; rwa [← pow_succ] at h
          have hpoly (x : ℝ) : mR⁻¹ + -(mR⁻¹ ^ 2) * (x - mR) + mR⁻¹ ^ 3 * (x - mR) ^ 2 +
              -(mR⁻¹ ^ 4) * (x - mR) ^ 3 + mR⁻¹ ^ 5 * (x - mR) ^ 4 = invT4 mR x := by
            unfold invT4; field_simp [hm_ne]; ring
          have hev (I' : MIv) (x : ℝ) (hI' : I'.Mem (x - mR)) :
              ((((u.add (u2.neg.mul I')).add (u3.mul I'.sq)).add
                (u4.neg.mul (I'.sq.mul I'))).add (u5.mul I'.sq.sq)).Mem (invT4 mR x) := by
            rw [← hpoly x]
            have h3 : (I'.sq.mul I').Mem ((x - mR) ^ 3) := by
              have h := MIv.mul_sound (MIv.sq_sound hI') hI'; rwa [← pow_succ] at h
            have h4 : I'.sq.sq.Mem ((x - mR) ^ 4) := by
              have h := MIv.sq_sound (MIv.sq_sound hI')
              have hp : ((x - mR) ^ 2) ^ 2 = (x - mR) ^ 4 := by ring
              rwa [hp] at h
            exact MIv.add_sound
              (MIv.add_sound
                (MIv.add_sound (MIv.add_sound hu (MIv.mul_sound hc1 hI'))
                  (MIv.mul_sound hu3 (MIv.sq_sound hI')))
                (MIv.mul_sound hc3 h3))
              (MIv.mul_sound hu5 h4)
          refine compT4_sound hcfg ht hu hc1 hu3 hc3 hu5 fun z hz => ?_
          rcases SwarTM.bound_sound hcfg ht hz hIok with ⟨_, _, hat, htb⟩
          rw [hpoly (f z)]
          have hbnd := inv_sub_invT4_bounds ha_pos ham hmb hat htb
          exact MIv.join_sound_between
            (MIv.sub_sound (MIv.inv_sound hib) (hev db bR hdb))
            (MIv.sub_sound (MIv.inv_sound hia) (hev da aR hda))
            hbnd.1 hbnd.2
        · simp only [hK4, Bool.false_eq_true, ↓reduceIte]
          exact SwarTM.top_sound cfg _
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    exact SwarTM.top_sound cfg _

/-- Exact degree-`K` (`K = 2, 3, 4`) SWAR inverse cube `(t⁻¹)³` on strictly positive `SwarTM`. -/
def SwarTM.invCube (cfg : SwarCfg) (t : SwarTM) : SwarTM :=
  let I := t.bound cfg
  if I.isPos && I.lo.ble I.hi then
    let m := (I.lo + I.hi) >>> 1
    let im := MIv.const m
    let ia := MIv.const I.lo
    let ib := MIv.const I.hi
    let da := ia.sub im
    let db := ib.sub im
    let u := im.inv
    let u2 := u.sq
    let u3 := u2.mul u
    let u4 := u2.sq
    let u5 := u4.mul u
    let c0 := u3
    let c1 := ((MIv.const C_THREE).mul u4).neg
    let c2 := (MIv.const C_SIX).mul u5
    if cfg.K.beq 2 then
      let eval (dx : MIv) := (c0.add (c1.mul dx)).add (c2.mul dx.sq)
      let rem := (ib.invCube.sub (eval db)).join (ia.invCube.sub (eval da))
      t.compT2 cfg m c0 c1 c2 rem
    else
      let u6 := u3.sq
      let c3 := ((MIv.const C_TEN).mul u6).neg
      if cfg.K.beq 3 then
        let eval (dx : MIv) :=
          ((c0.add (c1.mul dx)).add (c2.mul dx.sq)).add (c3.mul (dx.sq.mul dx))
        let rem := (MIv.const ZERO).join
          ((ia.invCube.sub (eval da)).join (ib.invCube.sub (eval db)))
        t.compT3 cfg m c0 c1 c2 c3 rem
      else if cfg.K.beq 4 then
        let u7 := u6.mul u
        let c4 := (MIv.const C_FIFTEEN).mul u7
        let eval (dx : MIv) :=
          (((c0.add (c1.mul dx)).add (c2.mul dx.sq)).add (c3.mul (dx.sq.mul dx))).add
            (c4.mul dx.sq.sq)
        let rem := (ib.invCube.sub (eval db)).join (ia.invCube.sub (eval da))
        t.compT4 cfg m c0 c1 c2 c3 c4 rem
      else SwarTM.top
  else SwarTM.top

lemma SwarTM.invCube_sound {cfg : SwarCfg} (hcfg : cfg.Valid) {t : SwarTM} {f : (Fin 5 → ℝ) → ℝ}
    (ht : t.Mem cfg f) : (t.invCube cfg).Mem cfg (fun z => (f z)⁻¹ ^ 3) := by
  let I := t.bound cfg
  unfold SwarTM.invCube
  change (if I.isPos && I.lo.ble I.hi then _ else SwarTM.top).Mem cfg _
  by_cases h1 : (I.isPos && I.lo.ble I.hi) = true
  · simp only [h1, ↓reduceIte]
    simp only [Bool.and_eq_true, MIv.isPos, Nat.ble_eq] at h1
    rcases h1 with ⟨⟨hIok, hIpos⟩, hle⟩
    let m := (I.lo + I.hi) >>> 1
    let aR := toReal I.lo; let bR := toReal I.hi; let mR := toReal m
    have ha_pos : 0 < aR := by
      have h0 : toReal ZERO < toReal I.lo := toReal_lt_toReal (by change BIAS < I.lo; omega)
      rwa [toReal_zero] at h0
    have ⟨ham, hmb⟩ := mid_between hle
    have hm_pos : 0 < mR := lt_of_lt_of_le ha_pos ham
    have hm_ne : mR ≠ 0 := hm_pos.ne'
    let im := MIv.const m; let ia := MIv.const I.lo; let ib := MIv.const I.hi
    let da := ia.sub im; let db := ib.sub im
    let u := im.inv; let u2 := u.sq; let u3 := u2.mul u; let u4 := u2.sq; let u5 := u4.mul u
    have him : im.Mem mR := MIv.const_sound m
    have hia : ia.Mem aR := MIv.const_sound I.lo
    have hib : ib.Mem bR := MIv.const_sound I.hi
    have hda : da.Mem (aR - mR) := MIv.sub_sound hia him
    have hdb : db.Mem (bR - mR) := MIv.sub_sound hib him
    have hu : u.Mem (mR⁻¹) := MIv.inv_sound him
    have hu2 : u2.Mem (mR⁻¹ ^ 2) := MIv.sq_sound hu
    have hu3 : u3.Mem (mR⁻¹ ^ 3) := by
      have h := MIv.mul_sound hu2 hu; rwa [← pow_succ] at h
    have hu4 : u4.Mem (mR⁻¹ ^ 4) := by
      have h := MIv.sq_sound hu2; have hp : (mR⁻¹ ^ 2) ^ 2 = mR⁻¹ ^ 4 := by ring; rwa [hp] at h
    have hu5 : u5.Mem (mR⁻¹ ^ 5) := by
      have h := MIv.mul_sound hu4 hu; rwa [← pow_succ] at h
    have hc1 : ((MIv.const C_THREE).mul u4).neg.Mem (-(3 * mR⁻¹ ^ 4)) := by
      have h3 : (MIv.const C_THREE).Mem 3 := by rw [← toReal_C_THREE]; exact MIv.const_sound _
      exact MIv.neg_sound (MIv.mul_sound h3 hu4)
    have hc2 : ((MIv.const C_SIX).mul u5).Mem (6 * mR⁻¹ ^ 5) := by
      have h6 : (MIv.const C_SIX).Mem 6 := by rw [← toReal_C_SIX]; exact MIv.const_sound _
      exact MIv.mul_sound h6 hu5
    by_cases hK2 : cfg.K.beq 2 = true
    · simp only [hK2, ↓reduceIte]
      have hpoly (x : ℝ) : mR⁻¹ ^ 3 + -(3 * mR⁻¹ ^ 4) * (x - mR) +
          (6 * mR⁻¹ ^ 5) * (x - mR) ^ 2 = invCubeT2 mR x := by
        unfold invCubeT2; field_simp [hm_ne]; ring
      have hev (I' : MIv) (x : ℝ) (hI' : I'.Mem (x - mR)) :
          ((u3.add (((MIv.const C_THREE).mul u4).neg.mul I')).add
            (((MIv.const C_SIX).mul u5).mul I'.sq)).Mem (invCubeT2 mR x) := by
        rw [← hpoly x]
        exact MIv.add_sound (MIv.add_sound hu3 (MIv.mul_sound hc1 hI'))
          (MIv.mul_sound hc2 (MIv.sq_sound hI'))
      refine compT2_sound hcfg ht hu3 hc1 hc2 fun z hz => ?_
      rcases SwarTM.bound_sound hcfg ht hz hIok with ⟨_, _, hat, htb⟩
      rw [hpoly (f z)]
      have hbnd := invCube_sub_invCubeT2_bounds ha_pos ham hmb hat htb
      exact MIv.join_sound_between
        (MIv.sub_sound (MIv.invCube_sound hib) (hev db bR hdb))
        (MIv.sub_sound (MIv.invCube_sound hia) (hev da aR hda))
        hbnd.1 hbnd.2
    · simp only [hK2, Bool.false_eq_true, ↓reduceIte]
      let u6 := u3.sq
      have hu6 : u6.Mem (mR⁻¹ ^ 6) := by
        have h := MIv.sq_sound hu3; have hp : (mR⁻¹ ^ 3) ^ 2 = mR⁻¹ ^ 6 := by ring; rwa [hp] at h
      have hc3 : ((MIv.const C_TEN).mul u6).neg.Mem (-(10 * mR⁻¹ ^ 6)) := by
        have h10 : (MIv.const C_TEN).Mem 10 := by rw [← toReal_C_TEN]; exact MIv.const_sound _
        exact MIv.neg_sound (MIv.mul_sound h10 hu6)
      by_cases hK3 : cfg.K.beq 3 = true
      · simp only [hK3, ↓reduceIte]
        have hpoly (x : ℝ) : mR⁻¹ ^ 3 + -(3 * mR⁻¹ ^ 4) * (x - mR) +
            (6 * mR⁻¹ ^ 5) * (x - mR) ^ 2 + -(10 * mR⁻¹ ^ 6) * (x - mR) ^ 3 =
            invCubeT3 mR x := by
          unfold invCubeT3; field_simp [hm_ne]; ring
        have hev (I' : MIv) (x : ℝ) (hI' : I'.Mem (x - mR)) :
            (((u3.add (((MIv.const C_THREE).mul u4).neg.mul I')).add
              (((MIv.const C_SIX).mul u5).mul I'.sq)).add
              (((MIv.const C_TEN).mul u6).neg.mul (I'.sq.mul I'))).Mem (invCubeT3 mR x) := by
          rw [← hpoly x]
          have h3 : (I'.sq.mul I').Mem ((x - mR) ^ 3) := by
            have h := MIv.mul_sound (MIv.sq_sound hI') hI'; rwa [← pow_succ] at h
          exact MIv.add_sound
            (MIv.add_sound (MIv.add_sound hu3 (MIv.mul_sound hc1 hI'))
              (MIv.mul_sound hc2 (MIv.sq_sound hI')))
            (MIv.mul_sound hc3 h3)
        refine compT3_sound hcfg ht hu3 hc1 hc2 hc3 fun z hz => ?_
        rcases SwarTM.bound_sound hcfg ht hz hIok with ⟨_, _, hat, htb⟩
        rw [hpoly (f z)]
        have hbnd := invCube_sub_invCubeT3_bounds ha_pos ham hmb hat htb
        have h0 : (MIv.const ZERO).Mem (0 : ℝ) := by rw [← toReal_zero]; exact MIv.const_sound ZERO
        have hmax : ((ia.invCube.sub (((u3.add (((MIv.const C_THREE).mul u4).neg.mul da)).add
              (((MIv.const C_SIX).mul u5).mul da.sq)).add
              (((MIv.const C_TEN).mul u6).neg.mul (da.sq.mul da)))).join
            (ib.invCube.sub (((u3.add (((MIv.const C_THREE).mul u4).neg.mul db)).add
              (((MIv.const C_SIX).mul u5).mul db.sq)).add
              (((MIv.const C_TEN).mul u6).neg.mul (db.sq.mul db))))).Mem
            (max (aR⁻¹ ^ 3 - invCubeT3 mR aR) (bR⁻¹ ^ 3 - invCubeT3 mR bR)) := by
          rcases le_total (aR⁻¹ ^ 3 - invCubeT3 mR aR) (bR⁻¹ ^ 3 - invCubeT3 mR bR) with hle' | hle'
          · rw [max_eq_right hle']
            exact MIv.join_sound_right (MIv.sub_sound (MIv.invCube_sound hib) (hev db bR hdb))
          · rw [max_eq_left hle']
            exact MIv.join_sound_left (MIv.sub_sound (MIv.invCube_sound hia) (hev da aR hda))
        exact MIv.join_sound_between h0 hmax hbnd.1 hbnd.2
      · simp only [hK3, Bool.false_eq_true, ↓reduceIte]
        by_cases hK4 : cfg.K.beq 4 = true
        · simp only [hK4, ↓reduceIte]
          let u7 := u6.mul u
          have hu7 : u7.Mem (mR⁻¹ ^ 7) := by
            have h := MIv.mul_sound hu6 hu; rwa [← pow_succ] at h
          have hc4 : ((MIv.const C_FIFTEEN).mul u7).Mem (15 * mR⁻¹ ^ 7) := by
            have h15 : (MIv.const C_FIFTEEN).Mem 15 := by
              rw [← toReal_C_FIFTEEN]; exact MIv.const_sound _
            exact MIv.mul_sound h15 hu7
          have hpoly (x : ℝ) : mR⁻¹ ^ 3 + -(3 * mR⁻¹ ^ 4) * (x - mR) +
              (6 * mR⁻¹ ^ 5) * (x - mR) ^ 2 + -(10 * mR⁻¹ ^ 6) * (x - mR) ^ 3 +
              (15 * mR⁻¹ ^ 7) * (x - mR) ^ 4 = invCubeT4 mR x := by
            unfold invCubeT4; field_simp [hm_ne]; ring
          have hev (I' : MIv) (x : ℝ) (hI' : I'.Mem (x - mR)) :
              ((((u3.add (((MIv.const C_THREE).mul u4).neg.mul I')).add
                (((MIv.const C_SIX).mul u5).mul I'.sq)).add
                (((MIv.const C_TEN).mul u6).neg.mul (I'.sq.mul I'))).add
                (((MIv.const C_FIFTEEN).mul u7).mul I'.sq.sq)).Mem (invCubeT4 mR x) := by
            rw [← hpoly x]
            have h3 : (I'.sq.mul I').Mem ((x - mR) ^ 3) := by
              have h := MIv.mul_sound (MIv.sq_sound hI') hI'; rwa [← pow_succ] at h
            have h4 : I'.sq.sq.Mem ((x - mR) ^ 4) := by
              have h := MIv.sq_sound (MIv.sq_sound hI')
              have hp : ((x - mR) ^ 2) ^ 2 = (x - mR) ^ 4 := by ring
              rwa [hp] at h
            exact MIv.add_sound
              (MIv.add_sound
                (MIv.add_sound (MIv.add_sound hu3 (MIv.mul_sound hc1 hI'))
                  (MIv.mul_sound hc2 (MIv.sq_sound hI')))
                (MIv.mul_sound hc3 h3))
              (MIv.mul_sound hc4 h4)
          refine compT4_sound hcfg ht hu3 hc1 hc2 hc3 hc4 fun z hz => ?_
          rcases SwarTM.bound_sound hcfg ht hz hIok with ⟨_, _, hat, htb⟩
          rw [hpoly (f z)]
          have hbnd := invCube_sub_invCubeT4_bounds ha_pos ham hmb hat htb
          exact MIv.join_sound_between
            (MIv.sub_sound (MIv.invCube_sound hib) (hev db bR hdb))
            (MIv.sub_sound (MIv.invCube_sound hia) (hev da aR hda))
            hbnd.1 hbnd.2
        · simp only [hK4, Bool.false_eq_true, ↓reduceIte]
          exact SwarTM.top_sound cfg _
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    exact SwarTM.top_sound cfg _

/-- Exact degree-`K` (`K = 2, 3, 4`) SWAR square root `√t` (valid down to `a = 0`). -/
def SwarTM.sqrtExact (cfg : SwarCfg) (t : SwarTM) : SwarTM :=
  let I := t.bound cfg
  if I.ok && (BIAS + 1).ble I.hi then
    let aCode := if BIAS.ble I.lo then I.lo else BIAS
    let m := (aCode + I.hi) >>> 1
    if aCode.ble I.hi && (BIAS + 1).ble m then
      let im := MIv.const m
      let ia := MIv.const aCode
      let ib := MIv.const I.hi
      let da := ia.sub im
      let db := ib.sub im
      let sm := im.sqrt
      let ism := sm.inv
      let umi := im.inv
      let c0 := sm
      let c1 := (MIv.const C_HALF).mul ism
      let c2 := ((MIv.const C_EIGHTH).mul (ism.mul umi)).neg
      if cfg.K.beq 2 then
        let eval (dx : MIv) := (c0.add (c1.mul dx)).add (c2.mul dx.sq)
        let rem := (ia.sqrt.sub (eval da)).join (ib.sqrt.sub (eval db))
        t.compT2 cfg m c0 c1 c2 rem
      else
        let umi2 := umi.sq
        let c3 := (MIv.const C_SIXTEENTH).mul (ism.mul umi2)
        if cfg.K.beq 3 then
          let eval (dx : MIv) :=
            ((c0.add (c1.mul dx)).add (c2.mul dx.sq)).add (c3.mul (dx.sq.mul dx))
          let rem := ((ia.sqrt.sub (eval da)).join (ib.sqrt.sub (eval db))).join (MIv.const ZERO)
          t.compT3 cfg m c0 c1 c2 c3 rem
        else if cfg.K.beq 4 then
          let umi3 := umi2.mul umi
          let c4 := ((MIv.const C_FIVE_128).mul (ism.mul umi3)).neg
          let eval (dx : MIv) :=
            (((c0.add (c1.mul dx)).add (c2.mul dx.sq)).add (c3.mul (dx.sq.mul dx))).add
              (c4.mul dx.sq.sq)
          let rem := (ia.sqrt.sub (eval da)).join (ib.sqrt.sub (eval db))
          t.compT4 cfg m c0 c1 c2 c3 c4 rem
        else SwarTM.top
    else SwarTM.top
  else SwarTM.top

lemma SwarTM.sqrtExact_sound {cfg : SwarCfg} (hcfg : cfg.Valid) {t : SwarTM}
    {f : (Fin 5 → ℝ) → ℝ} (ht : t.Mem cfg f) (hf0 : ∀ z, (∀ i, |z i| ≤ 1) → 0 ≤ f z) :
    (t.sqrtExact cfg).Mem cfg (fun z => Real.sqrt (f z)) := by
  let I := t.bound cfg
  unfold SwarTM.sqrtExact
  change (if I.ok && (BIAS + 1).ble I.hi then _ else SwarTM.top).Mem cfg _
  by_cases h1 : (I.ok && (BIAS + 1).ble I.hi) = true
  · simp only [h1, ↓reduceIte]
    simp only [Bool.and_eq_true, Nat.ble_eq] at h1
    rcases h1 with ⟨hIok, hIhi⟩
    let aCode := if BIAS.ble I.lo then I.lo else BIAS
    let m := (aCode + I.hi) >>> 1
    by_cases h2 : (aCode.ble I.hi && (BIAS + 1).ble m) = true
    · simp only [h2, ↓reduceIte]
      simp only [Bool.and_eq_true, Nat.ble_eq] at h2
      rcases h2 with ⟨hale, hmpos_nat⟩
      let aR := toReal aCode; let bR := toReal I.hi; let mR := toReal m
      have ha_nn : 0 ≤ aR := by
        have hge : BIAS ≤ aCode := by
          dsimp only [aCode]; split_ifs with hb
          · exact Nat.ble_eq.mp hb
          · exact le_rfl
        have h0 : toReal ZERO ≤ toReal aCode := toReal_mono hge
        rwa [toReal_zero] at h0
      have hm_pos : 0 < mR := by
        have h0 : toReal ZERO < toReal m := toReal_lt_toReal (by change BIAS < m; omega)
        rwa [toReal_zero] at h0
      have ⟨ham, hmb⟩ := mid_between hale
      have hb_nn : 0 ≤ bR := ha_nn.trans (ham.trans hmb)
      have hsm_pos : 0 < Real.sqrt mR := Real.sqrt_pos.2 hm_pos
      have hm_ne : mR ≠ 0 := hm_pos.ne'
      have hsm_ne : Real.sqrt mR ≠ 0 := hsm_pos.ne'
      let im := MIv.const m; let ia := MIv.const aCode; let ib := MIv.const I.hi
      let da := ia.sub im; let db := ib.sub im
      let sm := im.sqrt; let ism := sm.inv; let umi := im.inv
      have him : im.Mem mR := MIv.const_sound m
      have hia : ia.Mem aR := MIv.const_sound aCode
      have hib : ib.Mem bR := MIv.const_sound I.hi
      have hda : da.Mem (aR - mR) := MIv.sub_sound hia him
      have hdb : db.Mem (bR - mR) := MIv.sub_sound hib him
      have hsm : sm.Mem (Real.sqrt mR) := MIv.sqrt_sound him hm_pos.le
      have hism : ism.Mem ((Real.sqrt mR)⁻¹) := MIv.inv_sound hsm
      have humi : umi.Mem (mR⁻¹) := MIv.inv_sound him
      have hc1 : ((MIv.const C_HALF).mul ism).Mem ((1 / 2) * (Real.sqrt mR)⁻¹) := by
        have h : (MIv.const C_HALF).Mem (1 / 2) := by rw [← toReal_C_HALF]; exact MIv.const_sound _
        exact MIv.mul_sound h hism
      have hc2 : (((MIv.const C_EIGHTH).mul (ism.mul umi)).neg).Mem
          (-((1 / 8) * ((Real.sqrt mR)⁻¹ * mR⁻¹))) := by
        have h : (MIv.const C_EIGHTH).Mem (1 / 8) := by
          rw [← toReal_C_EIGHTH]; exact MIv.const_sound _
        exact MIv.neg_sound (MIv.mul_sound h (MIv.mul_sound hism humi))
      have hat_htb : ∀ z : Fin 5 → ℝ, (∀ i, |z i| ≤ 1) → aR ≤ f z ∧ f z ≤ bR := by
        intro z hz
        rcases SwarTM.bound_sound hcfg ht hz hIok with ⟨_, _, hlo, hhi⟩
        refine ⟨?_, hhi⟩
        dsimp only [aR, aCode]; split_ifs with hb
        · exact hlo
        · rw [show toReal BIAS = 0 from toReal_zero]; exact hf0 z hz
      by_cases hK2 : cfg.K.beq 2 = true
      · simp only [hK2, ↓reduceIte]
        have hpoly (x : ℝ) : Real.sqrt mR + ((1 / 2) * (Real.sqrt mR)⁻¹) * (x - mR) +
            (-((1 / 8) * ((Real.sqrt mR)⁻¹ * mR⁻¹))) * (x - mR) ^ 2 = sqrtT2 mR x := by
          unfold sqrtT2; field_simp [hm_ne, hsm_ne]; ring
        have hev (I' : MIv) (x : ℝ) (hI' : I'.Mem (x - mR)) :
            ((sm.add (((MIv.const C_HALF).mul ism).mul I')).add
              ((((MIv.const C_EIGHTH).mul (ism.mul umi)).neg).mul I'.sq)).Mem (sqrtT2 mR x) := by
          rw [← hpoly x]
          exact MIv.add_sound (MIv.add_sound hsm (MIv.mul_sound hc1 hI'))
            (MIv.mul_sound hc2 (MIv.sq_sound hI'))
        refine compT2_sound hcfg ht hsm hc1 hc2 fun z hz => ?_
        have ⟨hat, htb⟩ := hat_htb z hz
        rw [hpoly (f z)]
        have hbnd := sqrt_sub_sqrtT2_bounds ha_nn hm_pos ham hmb hat htb
        exact MIv.join_sound_between
          (MIv.sub_sound (MIv.sqrt_sound hia ha_nn) (hev da aR hda))
          (MIv.sub_sound (MIv.sqrt_sound hib hb_nn) (hev db bR hdb))
          hbnd.1 hbnd.2
      · simp only [hK2, Bool.false_eq_true, ↓reduceIte]
        let umi2 := umi.sq
        have humi2 : umi2.Mem (mR⁻¹ ^ 2) := MIv.sq_sound humi
        have hc3 : ((MIv.const C_SIXTEENTH).mul (ism.mul umi2)).Mem
            ((1 / 16) * ((Real.sqrt mR)⁻¹ * mR⁻¹ ^ 2)) := by
          have h : (MIv.const C_SIXTEENTH).Mem (1 / 16) := by
            rw [← toReal_C_SIXTEENTH]; exact MIv.const_sound _
          exact MIv.mul_sound h (MIv.mul_sound hism humi2)
        by_cases hK3 : cfg.K.beq 3 = true
        · simp only [hK3, ↓reduceIte]
          have hpoly (x : ℝ) : Real.sqrt mR + ((1 / 2) * (Real.sqrt mR)⁻¹) * (x - mR) +
              (-((1 / 8) * ((Real.sqrt mR)⁻¹ * mR⁻¹))) * (x - mR) ^ 2 +
              ((1 / 16) * ((Real.sqrt mR)⁻¹ * mR⁻¹ ^ 2)) * (x - mR) ^ 3 = sqrtT3 mR x := by
            unfold sqrtT3; field_simp [hm_ne, hsm_ne]; ring
          have hev (I' : MIv) (x : ℝ) (hI' : I'.Mem (x - mR)) :
              (((sm.add (((MIv.const C_HALF).mul ism).mul I')).add
                ((((MIv.const C_EIGHTH).mul (ism.mul umi)).neg).mul I'.sq)).add
                (((MIv.const C_SIXTEENTH).mul (ism.mul umi2)).mul (I'.sq.mul I'))).Mem
                (sqrtT3 mR x) := by
            rw [← hpoly x]
            have h3 : (I'.sq.mul I').Mem ((x - mR) ^ 3) := by
              have h := MIv.mul_sound (MIv.sq_sound hI') hI'; rwa [← pow_succ] at h
            exact MIv.add_sound
              (MIv.add_sound (MIv.add_sound hsm (MIv.mul_sound hc1 hI'))
                (MIv.mul_sound hc2 (MIv.sq_sound hI')))
              (MIv.mul_sound hc3 h3)
          refine compT3_sound hcfg ht hsm hc1 hc2 hc3 fun z hz => ?_
          have ⟨hat, htb⟩ := hat_htb z hz
          rw [hpoly (f z)]
          have hbnd := sqrt_sub_sqrtT3_bounds ha_nn hm_pos ham hmb hat htb
          have h0 : (MIv.const ZERO).Mem (0 : ℝ) := by
            rw [← toReal_zero]; exact MIv.const_sound ZERO
          have hmin : ((ia.sqrt.sub (((sm.add (((MIv.const C_HALF).mul ism).mul da)).add
                ((((MIv.const C_EIGHTH).mul (ism.mul umi)).neg).mul da.sq)).add
                (((MIv.const C_SIXTEENTH).mul (ism.mul umi2)).mul (da.sq.mul da)))).join
              (ib.sqrt.sub (((sm.add (((MIv.const C_HALF).mul ism).mul db)).add
                ((((MIv.const C_EIGHTH).mul (ism.mul umi)).neg).mul db.sq)).add
                (((MIv.const C_SIXTEENTH).mul (ism.mul umi2)).mul (db.sq.mul db))))).Mem
              (min (Real.sqrt aR - sqrtT3 mR aR) (Real.sqrt bR - sqrtT3 mR bR)) := by
            rcases le_total (Real.sqrt aR - sqrtT3 mR aR) (Real.sqrt bR - sqrtT3 mR bR) with h' | h'
            · rw [min_eq_left h']
              exact MIv.join_sound_left (MIv.sub_sound (MIv.sqrt_sound hia ha_nn) (hev da aR hda))
            · rw [min_eq_right h']
              exact MIv.join_sound_right (MIv.sub_sound (MIv.sqrt_sound hib hb_nn) (hev db bR hdb))
          exact MIv.join_sound_between hmin h0 hbnd.1 hbnd.2
        · simp only [hK3, Bool.false_eq_true, ↓reduceIte]
          by_cases hK4 : cfg.K.beq 4 = true
          · simp only [hK4, ↓reduceIte]
            let umi3 := umi2.mul umi
            have humi3 : umi3.Mem (mR⁻¹ ^ 3) := by
              have h := MIv.mul_sound humi2 humi; rwa [← pow_succ] at h
            have hc4 : (((MIv.const C_FIVE_128).mul (ism.mul umi3)).neg).Mem
                (-((5 / 128) * ((Real.sqrt mR)⁻¹ * mR⁻¹ ^ 3))) := by
              have h : (MIv.const C_FIVE_128).Mem (5 / 128) := by
                rw [← toReal_C_FIVE_128]; exact MIv.const_sound _
              exact MIv.neg_sound (MIv.mul_sound h (MIv.mul_sound hism humi3))
            have hpoly (x : ℝ) : Real.sqrt mR + ((1 / 2) * (Real.sqrt mR)⁻¹) * (x - mR) +
                (-((1 / 8) * ((Real.sqrt mR)⁻¹ * mR⁻¹))) * (x - mR) ^ 2 +
                ((1 / 16) * ((Real.sqrt mR)⁻¹ * mR⁻¹ ^ 2)) * (x - mR) ^ 3 +
                (-((5 / 128) * ((Real.sqrt mR)⁻¹ * mR⁻¹ ^ 3))) * (x - mR) ^ 4 = sqrtT4 mR x := by
              unfold sqrtT4; field_simp [hm_ne, hsm_ne]; ring
            have hev (I' : MIv) (x : ℝ) (hI' : I'.Mem (x - mR)) :
                ((((sm.add (((MIv.const C_HALF).mul ism).mul I')).add
                  ((((MIv.const C_EIGHTH).mul (ism.mul umi)).neg).mul I'.sq)).add
                  (((MIv.const C_SIXTEENTH).mul (ism.mul umi2)).mul (I'.sq.mul I'))).add
                  ((((MIv.const C_FIVE_128).mul (ism.mul umi3)).neg).mul I'.sq.sq)).Mem
                  (sqrtT4 mR x) := by
              rw [← hpoly x]
              have h3 : (I'.sq.mul I').Mem ((x - mR) ^ 3) := by
                have h := MIv.mul_sound (MIv.sq_sound hI') hI'; rwa [← pow_succ] at h
              have h4 : I'.sq.sq.Mem ((x - mR) ^ 4) := by
                have h := MIv.sq_sound (MIv.sq_sound hI')
                have hp : ((x - mR) ^ 2) ^ 2 = (x - mR) ^ 4 := by ring
                rwa [hp] at h
              exact MIv.add_sound
                (MIv.add_sound
                  (MIv.add_sound (MIv.add_sound hsm (MIv.mul_sound hc1 hI'))
                    (MIv.mul_sound hc2 (MIv.sq_sound hI')))
                  (MIv.mul_sound hc3 h3))
                (MIv.mul_sound hc4 h4)
            refine compT4_sound hcfg ht hsm hc1 hc2 hc3 hc4 fun z hz => ?_
            have ⟨hat, htb⟩ := hat_htb z hz
            rw [hpoly (f z)]
            have hbnd := sqrt_sub_sqrtT4_bounds ha_nn hm_pos ham hmb hat htb
            exact MIv.join_sound_between
              (MIv.sub_sound (MIv.sqrt_sound hia ha_nn) (hev da aR hda))
              (MIv.sub_sound (MIv.sqrt_sound hib hb_nn) (hev db bR hdb))
              hbnd.1 hbnd.2
          · simp only [hK4, Bool.false_eq_true, ↓reduceIte]
            exact SwarTM.top_sound cfg _
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      exact SwarTM.top_sound cfg _
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    exact SwarTM.top_sound cfg _

/-- Adaptive square-root lower bound: uses `sqrtSecant` near zero (`500 * a ≤ b`) and full-order
`sqrtExact` otherwise. Encloses some `0 ≤ g(z) ≤ √(f(z))` on `[-1, 1]^5`. -/
def SwarTM.sqrtSafe (cfg : SwarCfg) (t : SwarTM) : SwarTM :=
  let I := t.bound cfg
  if I.ok && (BIAS + 1).ble I.hi then
    let aNat := if BIAS.ble I.lo then I.lo - BIAS else 0
    let bNat := I.hi - BIAS
    if (500 * aNat).ble bNat then t.sqrtSecant cfg else t.sqrtExact cfg
  else SwarTM.top

lemma SwarTM.sqrtSafe_sound {cfg : SwarCfg} (hcfg : cfg.Valid) {t : SwarTM}
    {f : (Fin 5 → ℝ) → ℝ} (ht : t.Mem cfg f) (hf0 : ∀ z, (∀ i, |z i| ≤ 1) → 0 ≤ f z) :
    ∃ g : (Fin 5 → ℝ) → ℝ,
      (t.sqrtSafe cfg).Mem cfg g ∧
      ∀ z : Fin 5 → ℝ, (∀ i, |z i| ≤ 1) → 0 ≤ g z ∧ g z ≤ Real.sqrt (f z) := by
  let I := t.bound cfg
  unfold SwarTM.sqrtSafe
  change ∃ g, (if I.ok && (BIAS + 1).ble I.hi then _ else SwarTM.top).Mem cfg g ∧ _
  by_cases h1 : (I.ok && (BIAS + 1).ble I.hi) = true
  · simp only [h1, ↓reduceIte]
    let aNat := if BIAS.ble I.lo then I.lo - BIAS else 0
    let bNat := I.hi - BIAS
    by_cases h2 : (500 * aNat).ble bNat = true
    · simp only [h2, ↓reduceIte]
      exact SwarTM.sqrtSecant_sound hcfg ht hf0
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun z => Real.sqrt (f z), SwarTM.sqrtExact_sound hcfg ht hf0,
        fun z _ => ⟨Real.sqrt_nonneg _, le_rfl⟩⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun z => Real.sqrt (f z), SwarTM.top_sound cfg _,
      fun z _ => ⟨Real.sqrt_nonneg _, le_rfl⟩⟩

/-! #### 4.7 O(1) Constant-Shift Bitwise `restrictHalf` (`K = 2, 3, 4`, All 5 Axes) -/

/-- Exact integer binomial weight `2^(K - r) * C(r, k)`. -/
@[inline] def restrictWeight (K r k : Nat) : Nat :=
  Nat.shiftLeft (Nat.choose r k) (K - r)

/-- Accumulate `(r, k)` restriction terms for `k = 0..kLim - 1`. -/
def restrictLoopK (cfg : SwarCfg) (ax : Fin 5) (right : Bool)
    (pr nr : Nat) (r : Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, acc => acc
  | k + 1, acc =>
    let w := restrictWeight cfg.K r k
    let sh := Nat.mul (Nat.mul k (cfg.delta ax)) SW
    let tp := Nat.shiftRight (Nat.mul pr w) sh
    let tn := Nat.shiftRight (Nat.mul nr w) sh
    let acc' :=
      if !right && (k % 2 == 1) then (Nat.add acc.1 tn, Nat.add acc.2 tp)
      else (Nat.add acc.1 tp, Nat.add acc.2 tn)
    restrictLoopK cfg ax right pr nr r k acc'

/-- Accumulate exponent slices `r = 0..rLim - 1` for `restrictHalf`. -/
def restrictLoopR (cfg : SwarCfg) (ax : Fin 5) (right : Bool)
    (p n : Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, acc => acc
  | r + 1, acc =>
    let m := cfg.expMask ax r
    let pr := Nat.land p m
    let nr := Nat.land n m
    let acc' := restrictLoopK cfg ax right pr nr r (r + 1) acc
    restrictLoopR cfg ax right p n r acc'

/-- O(1) constant-shift bitwise restriction of `SwarTM` to the left (`right = false`) or
right (`right = true`) half along axis `ax : Fin 5` (`K = 2, 3, 4`). -/
def SwarTM.restrictHalf (cfg : SwarCfg) (t : SwarTM) (ax : Fin 5) (right : Bool) : SwarTM :=
  if t.ok then
    let acc := restrictLoopR cfg ax right t.pos t.neg (cfg.K + 1) (0, 0)
    let c := cancelOnlyWith cfg.topMask cfg.loMask acc.1 acc.2
    let pOut := shiftSlotsByWith cfg.keepKMask c.1 cfg.K
    let nOut := shiftSlotsByWith cfg.keepKMask c.2 cfg.K
    let dn := computeDegNorms cfg pOut nOut
    if dn.total.ble L1_CAP then
      ⟨pOut, nOut, Nat.add t.rad cfg.nMon, dn.m0, dn.m1, dn.m2, dn.m3, dn.m4, true⟩
    else SwarTM.top
  else SwarTM.top

private lemma restrictWeight_eq (K r k : Nat) :
    restrictWeight K r k = Nat.choose r k * 2 ^ (K - r) := by
  rw [restrictWeight, nat_shl_eq]

private lemma restrictWeight_le_16 {K r k : Nat} (hK : K ≤ 4) (hr : r ≤ K) (hk : k ≤ r) :
    restrictWeight K r k ≤ 16 := by
  rw [restrictWeight_eq]
  have hpow : Nat.choose r k ≤ 2 ^ r := by
    have h1 := Finset.single_le_sum (f := fun j => Nat.choose r j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (by omega : k < r + 1))
    rw [Nat.sum_range_choose] at h1
    exact h1
  have hmul : Nat.choose r k * 2 ^ (K - r) ≤ 2 ^ r * 2 ^ (K - r) := Nat.mul_le_mul_right _ hpow
  rw [← pow_add, Nat.add_sub_of_le hr] at hmul
  have h2K : 2 ^ K ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hK
  omega

private lemma monVal_sub_delta_mul {K s k : Nat} (ax : Fin 5)
    (hv : isValidSlot K s = true) (hk : k ≤ slotExp K s ax) (w : Fin 5 → ℝ) :
    monVal K (s - k * mDelta K ax) w * w ax ^ k = monVal K s w := by
  have hsub := valid_sub_delta_closed ax hv hk
  unfold monVal
  have hax : ax = 0 ∨ ax = 1 ∨ ax = 2 ∨ ax = 3 ∨ ax = 4 := by fin_cases ax <;> simp
  have h0 := hsub.2.2.2 0; have h1 := hsub.2.2.2 1; have h2 := hsub.2.2.2 2
  have h3 := hsub.2.2.2 3; have h4 := hsub.2.2.2 4
  rcases hax with rfl | rfl | rfl | rfl | rfl <;> (
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at h0 h1 h2 h3 h4
    rw [h0, h1, h2, h3, h4]
    have hadd : slotExp K s _ - k + k = slotExp K s _ := Nat.sub_add_cancel hk
    have hpow : w _ ^ (slotExp K s _ - k) * w _ ^ k = w _ ^ slotExp K s _ := by
      rw [← pow_add, hadd]
    linear_combination (by ring : _) * hpow)

private lemma monVal_halfSub_eq {K s : Nat} (ax : Fin 5) (right : Bool)
    (hv : isValidSlot K s = true) (hK : slotExp K s ax ≤ K) (w : Fin 5 → ℝ) :
    let r := slotExp K s ax
    let sgn : ℝ := if right then 1 else -1
    (2 : ℝ) ^ K * monVal K s (halfSub ax right w) =
      ∑ k ∈ Finset.range (r + 1),
        ((restrictWeight K r k : ℝ) * sgn ^ k) * monVal K (s - k * mDelta K ax) w := by
  intro r sgn
  have hpow_half : (2 : ℝ) ^ r * ((w ax + sgn) / 2) ^ r = (w ax + sgn) ^ r := by
    rw [div_pow, mul_div_cancel₀ _ (by positivity)]
  have hbinom : (w ax + sgn) ^ r =
      ∑ k ∈ Finset.range (r + 1), sgn ^ k * w ax ^ (r - k) * (Nat.choose r k : ℝ) := by
    rw [add_comm, add_pow]
  have hax : ax = 0 ∨ ax = 1 ∨ ax = 2 ∨ ax = 3 ∨ ax = 4 := by fin_cases ax <;> simp
  -- Factor `monVal K s (halfSub ax right w)` as `otherProd * ((w ax + sgn)/2)^r`.
  have hfactor : ∀ k ≤ r,
      monVal K (s - k * mDelta K ax) w * ((w ax + sgn) / 2) ^ r =
      monVal K s (halfSub ax right w) * w ax ^ (r - k) := by
    intro k hk
    have hsub := valid_sub_delta_closed ax hv hk
    have h0 := hsub.2.2.2 0; have h1 := hsub.2.2.2 1; have h2 := hsub.2.2.2 2
    have h3 := hsub.2.2.2 3; have h4 := hsub.2.2.2 4
    unfold monVal halfSub
    rcases hax with rfl | rfl | rfl | rfl | rfl <;> (
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at h0 h1 h2 h3 h4 ⊢
      rw [h0, h1, h2, h3, h4]
      dsimp only [r, sgn]; cases right <;> ring)
  -- Direct expansion via `h0..h4`!
  have h2K : (2 : ℝ) ^ K = (2 : ℝ) ^ (K - r) * (2 : ℝ) ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hK]
  have hsub_other : ∀ k ≤ r,
      let hsub := valid_sub_delta_closed ax hv hk
      monVal K (s - k * mDelta K ax) w =
        (match ax with
        | ⟨0, _⟩ => w 1 ^ slotExp K s 1 * w 2 ^ slotExp K s 2 * w 3 ^ slotExp K s 3 *
            w 4 ^ slotExp K s 4
        | ⟨1, _⟩ => w 0 ^ slotExp K s 0 * w 2 ^ slotExp K s 2 * w 3 ^ slotExp K s 3 *
            w 4 ^ slotExp K s 4
        | ⟨2, _⟩ => w 0 ^ slotExp K s 0 * w 1 ^ slotExp K s 1 * w 3 ^ slotExp K s 3 *
            w 4 ^ slotExp K s 4
        | ⟨3, _⟩ => w 0 ^ slotExp K s 0 * w 1 ^ slotExp K s 1 * w 2 ^ slotExp K s 2 *
            w 4 ^ slotExp K s 4
        | ⟨4, _⟩ => w 0 ^ slotExp K s 0 * w 1 ^ slotExp K s 1 * w 2 ^ slotExp K s 2 *
            w 3 ^ slotExp K s 3) * w ax ^ (r - k) := by
    intro k hk
    have hsub := valid_sub_delta_closed ax hv hk
    have h0 := hsub.2.2.2 0; have h1 := hsub.2.2.2 1; have h2 := hsub.2.2.2 2
    have h3 := hsub.2.2.2 3; have h4 := hsub.2.2.2 4
    unfold monVal
    rcases hax with rfl | rfl | rfl | rfl | rfl <;> (
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at h0 h1 h2 h3 h4 ⊢
      rw [h0, h1, h2, h3, h4]; dsimp only [r]; ring)
  set rest : ℝ := match ax with
    | ⟨0, _⟩ => w 1 ^ slotExp K s 1 * w 2 ^ slotExp K s 2 * w 3 ^ slotExp K s 3 *
        w 4 ^ slotExp K s 4
    | ⟨1, _⟩ => w 0 ^ slotExp K s 0 * w 2 ^ slotExp K s 2 * w 3 ^ slotExp K s 3 *
        w 4 ^ slotExp K s 4
    | ⟨2, _⟩ => w 0 ^ slotExp K s 0 * w 1 ^ slotExp K s 1 * w 3 ^ slotExp K s 3 *
        w 4 ^ slotExp K s 4
    | ⟨3, _⟩ => w 0 ^ slotExp K s 0 * w 1 ^ slotExp K s 1 * w 2 ^ slotExp K s 2 *
        w 4 ^ slotExp K s 4
    | ⟨4, _⟩ => w 0 ^ slotExp K s 0 * w 1 ^ slotExp K s 1 * w 2 ^ slotExp K s 2 *
        w 3 ^ slotExp K s 3
  have hmv_eq : monVal K s (halfSub ax right w) = rest * ((w ax + sgn) / 2) ^ r := by
    unfold monVal halfSub
    rcases hax with rfl | rfl | rfl | rfl | rfl <;> (
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, rest, r, sgn]
      cases right <;> ring)
  rw [hmv_eq, h2K]
  have hstep1 : (2 : ℝ) ^ (K - r) * (2 : ℝ) ^ r * (rest * ((w ax + sgn) / 2) ^ r) =
      rest * (2 : ℝ) ^ (K - r) * ((2 : ℝ) ^ r * ((w ax + sgn) / 2) ^ r) := by ring
  rw [hstep1, hpow_half, hbinom, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkr : k ≤ r := by have := Finset.mem_range.mp hk; omega
  rw [hsub_other k hkr, restrictWeight_eq]
  push_cast
  ring

private lemma restrictLoopK_spec {cfg : SwarCfg} (hcfg : cfg.Valid) (ax : Fin 5) (right : Bool)
    {p n : Nat} (hp : p < 2 ^ (mNSlots cfg.K * SW)) (hn : n < 2 ^ (mNSlots cfg.K * SW))
    (hL1 : (∑ s ∈ Finset.range (mNSlots cfg.K), slot p s) +
      (∑ s ∈ Finset.range (mNSlots cfg.K), slot n s) ≤ L1_CAP)
    {r : Nat} (hr : r ≤ cfg.K) :
    let m := cfg.expMask ax r
    let pr := Nat.land p m
    let nr := Nat.land n m
    let sliceL1 := ∑ s ∈ (Finset.range (mNSlots cfg.K)).filter
      (fun s => isValidSlot cfg.K s = true ∧ slotExp cfg.K s ax = r),
      (slot p s + slot n s)
    let sgn : ℝ := if right then 1 else -1
    ∀ (kLim : Nat) (acc : Nat × Nat), kLim ≤ r + 1 →
      acc.1 < 2 ^ (mNSlots cfg.K * SW) → acc.2 < 2 ^ (mNSlots cfg.K * SW) →
      ValidSupport cfg.K acc.1 → ValidSupport cfg.K acc.2 →
      (∑ s ∈ Finset.range (mNSlots cfg.K), (slot acc.1 s + slot acc.2 s)) +
        (∑ k ∈ Finset.range kLim, restrictWeight cfg.K r k) * sliceL1 ≤ 16 * L1_CAP →
      let out := restrictLoopK cfg ax right pr nr r kLim acc
      out.1 < 2 ^ (mNSlots cfg.K * SW) ∧ out.2 < 2 ^ (mNSlots cfg.K * SW) ∧
      ValidSupport cfg.K out.1 ∧ ValidSupport cfg.K out.2 ∧
      (∑ s ∈ Finset.range (mNSlots cfg.K), (slot out.1 s + slot out.2 s)) ≤
        (∑ s ∈ Finset.range (mNSlots cfg.K), (slot acc.1 s + slot acc.2 s)) +
        (∑ k ∈ Finset.range kLim, restrictWeight cfg.K r k) * sliceL1 ∧
      ∀ w : Fin 5 → ℝ, evalPoly cfg.K out.1 out.2 w =
        evalPoly cfg.K acc.1 acc.2 w +
        ∑ k ∈ Finset.range kLim, ((restrictWeight cfg.K r k : ℝ) * sgn ^ k) *
          ∑ s ∈ (Finset.range (mNSlots cfg.K)).filter
              (fun s => isValidSlot cfg.K s = true ∧ slotExp cfg.K s ax = r),
            (((slot p s : ℝ) - (slot n s : ℝ)) / (SCALE : ℝ)) *
              monVal cfg.K (s - k * mDelta cfg.K ax) w := by
  intro m pr nr sliceL1 sgn kLim
  have hpr_lt : pr < 2 ^ (mNSlots cfg.K * SW) := land_lt_of_left_lt hp
  have hnr_lt : nr < 2 ^ (mNSlots cfg.K * SW) := land_lt_of_left_lt hn
  have hpr_slot : ∀ s, slot pr s =
      if s < mNSlots cfg.K ∧ isValidSlot cfg.K s = true ∧ slotExp cfg.K s ax = r
      then slot p s else 0 := by
    intro s
    rw [show pr = p &&& m from rfl, slot_land, hcfg.hexp ax r hr s]
    split_ifs
    · rw [land_pow_two_sub_one, Nat.mod_eq_of_lt (slot_lt p s)]
    · simp
  have hnr_slot : ∀ s, slot nr s =
      if s < mNSlots cfg.K ∧ isValidSlot cfg.K s = true ∧ slotExp cfg.K s ax = r
      then slot n s else 0 := by
    intro s
    rw [show nr = n &&& m from rfl, slot_land, hcfg.hexp ax r hr s]
    split_ifs
    · rw [land_pow_two_sub_one, Nat.mod_eq_of_lt (slot_lt n s)]
    · simp
  have h16Cap : 16 * L1_CAP < 2 ^ SW1 := by norm_num [L1_CAP, SW1]
  have hSW1_lt : 2 ^ SW1 < 2 ^ SW := Nat.pow_lt_pow_right Nat.one_lt_two (by decide)
  induction kLim with
  | zero =>
    intro acc _ ha1 ha2 hv1 hv2 _
    exact ⟨ha1, ha2, hv1, hv2, by simp [restrictLoopK], fun w => by simp [restrictLoopK]⟩
  | succ k ih =>
    intro acc hkLim ha1 ha2 hv1 hv2 hbud
    have hkr : k ≤ r := by omega
    set wNat := restrictWeight cfg.K r k
    have hw16 : wNat ≤ 16 := restrictWeight_le_16 hcfg.hK_le hr hkr
    have hpr_mul := slot_mul_scalar hpr_lt (fun s hs => by
      have h1' : slot pr s ≤ slot p s := by rw [hpr_slot s]; split_ifs <;> omega
      have h2' := Finset.single_le_sum (f := slot p) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hs)
      have h3' := Nat.mul_le_mul (le_trans h1' (by omega : _ ≤ L1_CAP)) hw16
      omega)
    have hnr_mul := slot_mul_scalar hnr_lt (fun s hs => by
      have h1' : slot nr s ≤ slot n s := by rw [hnr_slot s]; split_ifs <;> omega
      have h2' := Finset.single_le_sum (f := slot n) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hs)
      have h3' := Nat.mul_le_mul (le_trans h1' (by omega : _ ≤ L1_CAP)) hw16
      omega)
    set tp := Nat.shiftRight (Nat.mul pr wNat) (Nat.mul (Nat.mul k (cfg.delta ax)) SW)
    set tn := Nat.shiftRight (Nat.mul nr wNat) (Nat.mul (Nat.mul k (cfg.delta ax)) SW)
    have htp_eq : tp = (pr * wNat) >>> (k * mDelta cfg.K ax * SW) := by
      dsimp only [tp]; rw [nat_mul_eq, nat_mul_eq, nat_mul_eq, hcfg.hdelta ax]; rfl
    have htn_eq : tn = (nr * wNat) >>> (k * mDelta cfg.K ax * SW) := by
      dsimp only [tn]; rw [nat_mul_eq, nat_mul_eq, nat_mul_eq, hcfg.hdelta ax]; rfl
    have htp_lt : tp < 2 ^ (mNSlots cfg.K * SW) := by
      rw [htp_eq, Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hpr_mul.1
    have htn_lt : tn < 2 ^ (mNSlots cfg.K * SW) := by
      rw [htn_eq, Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hnr_mul.1
    have htp_slot : ∀ t, slot tp t = slot pr (t + k * mDelta cfg.K ax) * wNat := by
      intro t; rw [htp_eq, slot_shiftRight_slots, hpr_mul.2]
    have htn_slot : ∀ t, slot tn t = slot nr (t + k * mDelta cfg.K ax) * wNat := by
      intro t; rw [htn_eq, slot_shiftRight_slots, hnr_mul.2]
    have hvp_tp : ValidSupport cfg.K tp := fun t ht => by
      rw [htp_slot t, hpr_slot _]
      split_ifs with hc
      · have hsub := valid_sub_delta_closed ax hc.2.1 (by omega : k ≤ slotExp cfg.K _ ax)
        have heq : t + k * mDelta cfg.K ax - k * mDelta cfg.K ax = t := by omega
        rw [heq] at hsub; rw [hsub.2.1] at ht; exact absurd ht (by decide)
      · simp
    have hvn_tn : ValidSupport cfg.K tn := fun t ht => by
      rw [htn_slot t, hnr_slot _]
      split_ifs with hc
      · have hsub := valid_sub_delta_closed ax hc.2.1 (by omega : k ≤ slotExp cfg.K _ ax)
        have heq : t + k * mDelta cfg.K ax - k * mDelta cfg.K ax = t := by omega
        rw [heq] at hsub; rw [hsub.2.1] at ht; exact absurd ht (by decide)
      · simp
    -- Sum of `slot tp t + slot tn t` equals `wNat * sliceL1`!
    have hsum_t : ∑ t ∈ Finset.range (mNSlots cfg.K), (slot tp t + slot tn t) =
        wNat * sliceL1 := by
      let S_r := (Finset.range (mNSlots cfg.K)).filter
        (fun s => isValidSlot cfg.K s = true ∧ slotExp cfg.K s ax = r)
      have hbij : ∑ t ∈ (Finset.range (mNSlots cfg.K)).filter
            (fun t => t + k * mDelta cfg.K ax ∈ S_r),
            (slot tp t + slot tn t) =
          ∑ s ∈ S_r, (slot p s + slot n s) * wNat := by
        refine Finset.sum_bij (fun t _ => t + k * mDelta cfg.K ax) ?_ ?_ ?_ ?_
        · intro t ht; exact (Finset.mem_filter.mp ht).2
        · intro t1 _ t2 _ h; omega
        · intro s hs
          have hs' := Finset.mem_filter.mp hs
          have hsub := valid_sub_delta_closed ax hs'.2.1 (by omega : k ≤ slotExp cfg.K s ax)
          refine ⟨s - k * mDelta cfg.K ax, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨valid_slot_lt_nSlots hsub.2.1, by rwa [Nat.sub_add_cancel hsub.1]⟩
        · intro t ht
          have hm' := Finset.mem_filter.mp (Finset.mem_filter.mp ht).2
          have hcond : t + k * mDelta cfg.K ax < mNSlots cfg.K ∧
              isValidSlot cfg.K (t + k * mDelta cfg.K ax) = true ∧
              slotExp cfg.K (t + k * mDelta cfg.K ax) ax = r :=
            ⟨Finset.mem_range.mp hm'.1, hm'.2.1, hm'.2.2⟩
          rw [htp_slot t, htn_slot t, hpr_slot _, hnr_slot _]
          simp only [hcond, and_self, ↓reduceIte]; ring
      have hsub_eq : ∑ t ∈ Finset.range (mNSlots cfg.K), (slot tp t + slot tn t) =
          ∑ t ∈ (Finset.range (mNSlots cfg.K)).filter
            (fun t => t + k * mDelta cfg.K ax ∈ S_r), (slot tp t + slot tn t) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnf => ?_
        simp only [Finset.mem_filter, not_and] at hnf
        have hnot : ¬ (t + k * mDelta cfg.K ax < mNSlots cfg.K ∧
            isValidSlot cfg.K (t + k * mDelta cfg.K ax) = true ∧
            slotExp cfg.K (t + k * mDelta cfg.K ax) ax = r) := by
          intro hc; apply hnf ht
          simp only [S_r, Finset.mem_filter, Finset.mem_range]; exact hc
        rw [htp_slot t, htn_slot t, hpr_slot _, hnr_slot _]
        simp [hnot]
      rw [hsub_eq, hbij, ← Finset.sum_mul, Nat.mul_comm]
    -- Exact `evalPoly cfg.K tp tn w`!
    have heval_t : ∀ w : Fin 5 → ℝ,
        evalPoly cfg.K tp tn w =
          (wNat : ℝ) * ∑ s ∈ (Finset.range (mNSlots cfg.K)).filter
            (fun s => isValidSlot cfg.K s = true ∧ slotExp cfg.K s ax = r),
            (((slot p s : ℝ) - (slot n s : ℝ)) / (SCALE : ℝ)) *
              monVal cfg.K (s - k * mDelta cfg.K ax) w := by
      intro w
      let S_r := (Finset.range (mNSlots cfg.K)).filter
        (fun s => isValidSlot cfg.K s = true ∧ slotExp cfg.K s ax = r)
      unfold evalPoly
      have hsub_eq : ∑ t ∈ Finset.range (mNSlots cfg.K),
            (((slot tp t : ℝ) - (slot tn t : ℝ)) / (SCALE : ℝ)) * monVal cfg.K t w =
          ∑ t ∈ (Finset.range (mNSlots cfg.K)).filter (fun t => t + k * mDelta cfg.K ax ∈ S_r),
            (((slot tp t : ℝ) - (slot tn t : ℝ)) / (SCALE : ℝ)) * monVal cfg.K t w := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnf => ?_
        simp only [Finset.mem_filter, not_and] at hnf
        have hnot : ¬ (t + k * mDelta cfg.K ax < mNSlots cfg.K ∧
            isValidSlot cfg.K (t + k * mDelta cfg.K ax) = true ∧
            slotExp cfg.K (t + k * mDelta cfg.K ax) ax = r) := by
          intro hc; apply hnf ht
          simp only [S_r, Finset.mem_filter, Finset.mem_range]; exact hc
        rw [htp_slot t, htn_slot t, hpr_slot _, hnr_slot _]
        simp [hnot]
      rw [hsub_eq, Finset.mul_sum]
      refine Finset.sum_bij (fun t _ => t + k * mDelta cfg.K ax) ?_ ?_ ?_ ?_
      · intro t ht; exact (Finset.mem_filter.mp ht).2
      · intro t1 _ t2 _ h; omega
      · intro s hs
        have hs' := Finset.mem_filter.mp hs
        have hsub := valid_sub_delta_closed ax hs'.2.1 (by omega : k ≤ slotExp cfg.K s ax)
        refine ⟨s - k * mDelta cfg.K ax, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨valid_slot_lt_nSlots hsub.2.1, by rwa [Nat.sub_add_cancel hsub.1]⟩
      · intro t ht
        have hm' := Finset.mem_filter.mp (Finset.mem_filter.mp ht).2
        have hcond : t + k * mDelta cfg.K ax < mNSlots cfg.K ∧
            isValidSlot cfg.K (t + k * mDelta cfg.K ax) = true ∧
            slotExp cfg.K (t + k * mDelta cfg.K ax) ax = r :=
          ⟨Finset.mem_range.mp hm'.1, hm'.2.1, hm'.2.2⟩
        have hback : t + k * mDelta cfg.K ax - k * mDelta cfg.K ax = t := by omega
        rw [htp_slot t, htn_slot t, hpr_slot _, hnr_slot _, hback]
        simp only [hcond, and_self, ↓reduceIte]
        push_cast; ring
    have hbud_split : ∑ j ∈ Finset.range (k + 1), restrictWeight cfg.K r j =
        (∑ j ∈ Finset.range k, restrictWeight cfg.K r j) + wNat := Finset.sum_range_succ _ _
    rw [hbud_split, add_mul] at hbud
    set flip := !right && (k % 2 == 1)
    set acc' := if flip then (Nat.add acc.1 tn, Nat.add acc.2 tp)
                else (Nat.add acc.1 tp, Nat.add acc.2 tn)
    have hadd_ok :
        acc'.1 < 2 ^ (mNSlots cfg.K * SW) ∧ acc'.2 < 2 ^ (mNSlots cfg.K * SW) ∧
        ValidSupport cfg.K acc'.1 ∧ ValidSupport cfg.K acc'.2 ∧
        (∑ s ∈ Finset.range (mNSlots cfg.K), (slot acc'.1 s + slot acc'.2 s)) =
          (∑ s ∈ Finset.range (mNSlots cfg.K), (slot acc.1 s + slot acc.2 s)) + wNat * sliceL1 ∧
        ∀ w : Fin 5 → ℝ, evalPoly cfg.K acc'.1 acc'.2 w =
          evalPoly cfg.K acc.1 acc.2 w + (sgn ^ k) * evalPoly cfg.K tp tn w := by
      have hsl_bound : ∀ s < mNSlots cfg.K,
          slot acc.1 s + slot acc.2 s + (slot tp s + slot tn s) < 2 ^ SW := by
        intro s hs
        have h1' := Finset.single_le_sum (f := fun i => slot acc.1 i + slot acc.2 i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
        have h2' := Finset.single_le_sum (f := fun i => slot tp i + slot tn i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
        rw [hsum_t] at h2'
        omega
      by_cases hfl : flip = true
      · have hsgn_k : sgn ^ k = -1 := by
          simp only [flip, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hfl
          dsimp only [sgn]; rw [hfl.1]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [neg_one_pow_eq_pow_mod_two, hfl.2]; norm_num
        have ha1' := add_lt_of_slot_add_lt ha1 htn_lt (fun s hs => by have := hsl_bound s hs; omega)
        have ha2' := add_lt_of_slot_add_lt ha2 htp_lt (fun s hs => by have := hsl_bound s hs; omega)
        have heq1 : acc'.1 = acc.1 + tn := by simp [acc', hfl, nat_add_eq]
        have heq2 : acc'.2 = acc.2 + tp := by simp [acc', hfl, nat_add_eq]
        rw [heq1, heq2]
        refine ⟨ha1'.1, ha2'.1,
          fun s hs => by rw [ha1'.2 s, hv1 s hs, hvn_tn s hs],
          fun s hs => by rw [ha2'.2 s, hv2 s hs, hvp_tp s hs], ?_, fun w => ?_⟩
        · have hrew : ∑ s ∈ Finset.range (mNSlots cfg.K),
              (slot (acc.1 + tn) s + slot (acc.2 + tp) s) =
              ∑ s ∈ Finset.range (mNSlots cfg.K),
                ((slot acc.1 s + slot acc.2 s) + (slot tp s + slot tn s)) :=
            Finset.sum_congr rfl fun s _ => by rw [ha1'.2 s, ha2'.2 s]; omega
          rw [hrew, Finset.sum_add_distrib, hsum_t]
        · rw [hsgn_k]; unfold evalPoly
          rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [ha1'.2 s, ha2'.2 s]; push_cast; ring
      · have hsgn_k : sgn ^ k = 1 := by
          dsimp only [sgn]
          cases hr' : right
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hmod : k % 2 = 0 := by
              have : ¬ (k % 2 == 1) = true := by
                intro hodd; apply hfl; simp [flip, hr', hodd]
              simp only [beq_iff_eq] at this; omega
            rw [neg_one_pow_eq_pow_mod_two, hmod]; norm_num
          · simp
        have ha1' := add_lt_of_slot_add_lt ha1 htp_lt (fun s hs => by have := hsl_bound s hs; omega)
        have ha2' := add_lt_of_slot_add_lt ha2 htn_lt (fun s hs => by have := hsl_bound s hs; omega)
        have heq1 : acc'.1 = acc.1 + tp := by simp [acc', hfl, nat_add_eq]
        have heq2 : acc'.2 = acc.2 + tn := by simp [acc', hfl, nat_add_eq]
        rw [heq1, heq2]
        refine ⟨ha1'.1, ha2'.1,
          fun s hs => by rw [ha1'.2 s, hv1 s hs, hvp_tp s hs],
          fun s hs => by rw [ha2'.2 s, hv2 s hs, hvn_tn s hs], ?_, fun w => ?_⟩
        · have hrew : ∑ s ∈ Finset.range (mNSlots cfg.K),
              (slot (acc.1 + tp) s + slot (acc.2 + tn) s) =
              ∑ s ∈ Finset.range (mNSlots cfg.K),
                ((slot acc.1 s + slot acc.2 s) + (slot tp s + slot tn s)) :=
            Finset.sum_congr rfl fun s _ => by rw [ha1'.2 s, ha2'.2 s]; omega
          rw [hrew, Finset.sum_add_distrib, hsum_t]
        · rw [hsgn_k, one_mul]; unfold evalPoly
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [ha1'.2 s, ha2'.2 s]; push_cast; ring
    have hrec := ih acc' (by omega) hadd_ok.1 hadd_ok.2.1 hadd_ok.2.2.1 hadd_ok.2.2.2.1
      (by rw [hadd_ok.2.2.2.2.1]; omega)
    dsimp only [restrictLoopK]
    refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, ?_, fun w => ?_⟩
    · rw [hbud_split, add_mul]; have hle := hrec.2.2.2.2.1; rw [hadd_ok.2.2.2.2.1] at hle; omega
    · rw [hrec.2.2.2.2.2 w, hadd_ok.2.2.2.2.2 w, heval_t w, Finset.sum_range_succ]
      ring

private lemma restrictLoopR_spec {cfg : SwarCfg} (hcfg : cfg.Valid) (ax : Fin 5) (right : Bool)
    {p n : Nat} (hp : p < 2 ^ (mNSlots cfg.K * SW)) (hn : n < 2 ^ (mNSlots cfg.K * SW))
    (hL1 : (∑ s ∈ Finset.range (mNSlots cfg.K), slot p s) +
      (∑ s ∈ Finset.range (mNSlots cfg.K), slot n s) ≤ L1_CAP) :
    let sliceL1 (r : Nat) := ∑ s ∈ (Finset.range (mNSlots cfg.K)).filter
      (fun s => isValidSlot cfg.K s = true ∧ slotExp cfg.K s ax = r),
      (slot p s + slot n s)
    let sgn : ℝ := if right then 1 else -1
    ∀ (rLim : Nat) (acc : Nat × Nat), rLim ≤ cfg.K + 1 →
      acc.1 < 2 ^ (mNSlots cfg.K * SW) → acc.2 < 2 ^ (mNSlots cfg.K * SW) →
      ValidSupport cfg.K acc.1 → ValidSupport cfg.K acc.2 →
      (∑ s ∈ Finset.range (mNSlots cfg.K), (slot acc.1 s + slot acc.2 s)) +
        2 ^ cfg.K * (∑ r ∈ Finset.range rLim, sliceL1 r) ≤ 16 * L1_CAP →
      let out := restrictLoopR cfg ax right p n rLim acc
      out.1 < 2 ^ (mNSlots cfg.K * SW) ∧ out.2 < 2 ^ (mNSlots cfg.K * SW) ∧
      ValidSupport cfg.K out.1 ∧ ValidSupport cfg.K out.2 ∧
      (∑ s ∈ Finset.range (mNSlots cfg.K), (slot out.1 s + slot out.2 s)) ≤ 16 * L1_CAP ∧
      ∀ w : Fin 5 → ℝ, evalPoly cfg.K out.1 out.2 w =
        evalPoly cfg.K acc.1 acc.2 w +
        ∑ r ∈ Finset.range rLim,
          ∑ s ∈ (Finset.range (mNSlots cfg.K)).filter
              (fun s => isValidSlot cfg.K s = true ∧ slotExp cfg.K s ax = r),
            (((slot p s : ℝ) - (slot n s : ℝ)) / (SCALE : ℝ)) *
              ((2 : ℝ) ^ cfg.K * monVal cfg.K s (halfSub ax right w)) := by
  intro sliceL1 sgn rLim
  induction rLim with
  | zero =>
    intro acc _ ha1 ha2 hv1 hv2 hbud
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero] at hbud
    exact ⟨ha1, ha2, hv1, hv2, hbud, fun w => by simp [restrictLoopR]⟩
  | succ r ih =>
    intro acc hrLim ha1 ha2 hv1 hv2 hbud
    have hr : r ≤ cfg.K := by omega
    have hw_sum : ∑ k ∈ Finset.range (r + 1), restrictWeight cfg.K r k = 2 ^ cfg.K := by
      have hrew : ∑ k ∈ Finset.range (r + 1), restrictWeight cfg.K r k =
          (∑ k ∈ Finset.range (r + 1), Nat.choose r k) * 2 ^ (cfg.K - r) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => restrictWeight_eq cfg.K r k
      rw [hrew, Nat.sum_range_choose, ← pow_add, Nat.add_sub_of_le hr]
    rw [Finset.sum_range_succ, mul_add] at hbud
    have hk_spec := restrictLoopK_spec hcfg ax right hp hn hL1 hr (r + 1) acc le_rfl ha1 ha2
      hv1 hv2 (by rw [hw_sum]; omega)
    set acc' := restrictLoopK cfg ax right (Nat.land p (cfg.expMask ax r))
      (Nat.land n (cfg.expMask ax r)) r (r + 1) acc
    have hrec := ih acc' (by omega) hk_spec.1 hk_spec.2.1 hk_spec.2.2.1 hk_spec.2.2.2.1
      (by have hle := hk_spec.2.2.2.2.1; rw [hw_sum] at hle; omega)
    dsimp only [restrictLoopR]
    refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, fun w => ?_⟩
    rw [hrec.2.2.2.2.2 w, hk_spec.2.2.2.2.2 w, Finset.sum_range_succ]
    -- Swap sums over `k` and `s` and apply `monVal_halfSub_eq`!
    have hswap :
        ∑ k ∈ Finset.range (r + 1), ((restrictWeight cfg.K r k : ℝ) * sgn ^ k) *
          ∑ s ∈ (Finset.range (mNSlots cfg.K)).filter
              (fun s => isValidSlot cfg.K s = true ∧ slotExp cfg.K s ax = r),
            (((slot p s : ℝ) - (slot n s : ℝ)) / (SCALE : ℝ)) *
              monVal cfg.K (s - k * mDelta cfg.K ax) w =
        ∑ s ∈ (Finset.range (mNSlots cfg.K)).filter
            (fun s => isValidSlot cfg.K s = true ∧ slotExp cfg.K s ax = r),
          (((slot p s : ℝ) - (slot n s : ℝ)) / (SCALE : ℝ)) *
            ((2 : ℝ) ^ cfg.K * monVal cfg.K s (halfSub ax right w)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' := (Finset.mem_filter.mp hs).2
      have hmv := monVal_halfSub_eq (K := cfg.K) ax right hs'.1 (by rw [hs'.2]; exact hr) w
      dsimp only at hmv
      rw [hmv, hs'.2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hswap]; ring

lemma SwarTM.restrictHalf_sound {cfg : SwarCfg} (hcfg : cfg.Valid) {t : SwarTM}
    {f : (Fin 5 → ℝ) → ℝ} (ax : Fin 5) (right : Bool) (ht : t.Mem cfg f) :
    (t.restrictHalf cfg ax right).Mem cfg (fun w => f (halfSub ax right w)) := by
  intro hok
  unfold SwarTM.restrictHalf at hok ⊢
  by_cases h1 : t.ok = true
  · simp only [h1, ↓reduceIte] at hok ⊢
    rcases ht h1 with ⟨hp, hn, hvp, hvn, _, hcap, hfe⟩
    have hL1 : (∑ s ∈ Finset.range (mNSlots cfg.K), slot t.pos s) +
        (∑ s ∈ Finset.range (mNSlots cfg.K), slot t.neg s) ≤ L1_CAP :=
      (mem_l1_le hcfg ht h1).trans hcap
    -- Partition of valid slots by `slotExp cfg.K s ax ∈ [0, cfg.K]`!
    have hpart_nat :
        ∑ r ∈ Finset.range (cfg.K + 1),
          ∑ s ∈ (Finset.range (mNSlots cfg.K)).filter
              (fun s => isValidSlot cfg.K s = true ∧ slotExp cfg.K s ax = r),
            (slot t.pos s + slot t.neg s) ≤ L1_CAP := by
      have hfib :
          ∑ r ∈ Finset.range (cfg.K + 1),
            ∑ s ∈ ((Finset.range (mNSlots cfg.K)).filter (fun s => isValidSlot cfg.K s = true)).filter
                (fun s => slotExp cfg.K s ax = r),
              (slot t.pos s + slot t.neg s) =
          ∑ s ∈ (Finset.range (mNSlots cfg.K)).filter (fun s => isValidSlot cfg.K s = true),
            (slot t.pos s + slot t.neg s) := by
        refine Finset.sum_fiberwise_of_maps_to (fun s hs => ?_) _
        have hv := (Finset.mem_filter.mp hs).2
        have ⟨_, hsum⟩ := slot_decomp hv
        have hdK := ((isValidSlot_iff cfg.K s).mp hv).1
        have hexp_le : slotExp cfg.K s ax ≤ cfg.K := by
          fin_cases ax <;> omega
        exact Finset.mem_range.mpr (by omega)
      have hfilt_eq : ∀ r,
          (Finset.range (mNSlots cfg.K)).filter
            (fun s => isValidSlot cfg.K s = true ∧ slotExp cfg.K s ax = r) =
          ((Finset.range (mNSlots cfg.K)).filter (fun s => isValidSlot cfg.K s = true)).filter
            (fun s => slotExp cfg.K s ax = r) := fun r => by
        ext s; simp [Finset.mem_filter, and_assoc]
      simp_rw [hfilt_eq]
      rw [hfib]
      have hsub := Finset.sum_le_sum_of_subset
        (f := fun s => slot t.pos s + slot t.neg s)
        (Finset.filter_subset (fun s => isValidSlot cfg.K s = true) (Finset.range (mNSlots cfg.K)))
      rw [Finset.sum_add_distrib] at hsub
      exact hsub.trans hL1
    have h2K_le : 2 ^ cfg.K ≤ 16 := Nat.pow_le_pow_right (by decide) hcfg.hK_le
    have hbud0 : (∑ s ∈ Finset.range (mNSlots cfg.K), (slot 0 s + slot 0 s)) +
        2 ^ cfg.K * ∑ r ∈ Finset.range (cfg.K + 1),
          ∑ s ∈ (Finset.range (mNSlots cfg.K)).filter
            (fun s => isValidSlot cfg.K s = true ∧ slotExp cfg.K s ax = r),
            (slot t.pos s + slot t.neg s) ≤ 16 * L1_CAP := by
      simp only [slot_zero, add_zero, Finset.sum_const_zero, zero_add]
      exact Nat.mul_le_mul h2K_le hpart_nat
    have hacc := restrictLoopR_spec hcfg ax right hp hn hL1 (cfg.K + 1) (0, 0) le_rfl
      (by positivity) (by positivity) (fun _ _ => slot_zero _) (fun _ _ => slot_zero _) hbud0
    set acc := restrictLoopR cfg ax right t.pos t.neg (cfg.K + 1) (0, 0)
    have h16Cap : 16 * L1_CAP < 2 ^ SW1 := by norm_num [L1_CAP, SW1]
    have hc := cancelOnlyWith_spec hcfg.htop_lt hcfg.htop hcfg.hlo_lt hcfg.hlo hacc.1 hacc.2.1
      (fun s hs => by
        have h1' := Finset.single_le_sum (f := fun i => slot acc.1 i + slot acc.2 i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
        have := hacc.2.2.2.2.1; omega)
      (fun s hs => by
        have h1' := Finset.single_le_sum (f := fun i => slot acc.1 i + slot acc.2 i)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
        have := hacc.2.2.2.2.1; omega)
    set c := cancelOnlyWith cfg.topMask cfg.loMask acc.1 acc.2
    have hK_lt_SW : cfg.K < SW := by have := hcfg.hK_le; unfold SW; omega
    have hsp := shiftSlotsByWith_spec hK_lt_SW hc.1 hcfg.hkeepK_lt hcfg.hkeepK
    have hsn := shiftSlotsByWith_spec hK_lt_SW hc.2.1 hcfg.hkeepK_lt hcfg.hkeepK
    set pOut := shiftSlotsByWith cfg.keepKMask c.1 cfg.K
    set nOut := shiftSlotsByWith cfg.keepKMask c.2 cfg.K
    have hvp_c : ValidSupport cfg.K c.1 := fun s hs => by rw [hc.2.2.1 s, hacc.2.2.1 s hs]; simp
    have hvn_c : ValidSupport cfg.K c.2 := fun s hs => by rw [hc.2.2.2 s, hacc.2.2.2.1 s hs]; simp
    have hvp_o : ValidSupport cfg.K pOut := fun s hs => by rw [hsp.2 s, hvp_c s hs]; simp
    have hvn_o : ValidSupport cfg.K nOut := fun s hs => by rw [hsn.2 s, hvn_c s hs]; simp
    have hsum160 : ∑ s ∈ Finset.range (mNSlots cfg.K), (slot pOut s + slot nOut s) < 2 ^ 160 := by
      have hle : ∑ s ∈ Finset.range (mNSlots cfg.K), (slot pOut s + slot nOut s) ≤
          ∑ s ∈ Finset.range (mNSlots cfg.K), (slot acc.1 s + slot acc.2 s) := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [hsp.2 s, hsn.2 s]
        have h1' : slot c.1 s / 2 ^ cfg.K ≤ slot c.1 s := Nat.div_le_self _ _
        have h2' : slot c.2 s / 2 ^ cfg.K ≤ slot c.2 s := Nat.div_le_self _ _
        rw [hc.2.2.1 s, hc.2.2.2 s] at h1' h2'
        omega
      have : 16 * L1_CAP < 2 ^ 160 := by norm_num [L1_CAP]
      have := hacc.2.2.2.2.1
      omega
    have hdn := computeDegNorms_spec hcfg hsp.1 hsn.1 hsum160
    set dn := computeDegNorms cfg pOut nOut
    by_cases hcap_ok : dn.total.ble L1_CAP = true
    · simp only [hcap_ok, ↓reduceIte] at hok ⊢
      refine ⟨hsp.1, hsn.1, hvp_o, hvn_o, fun d hd => ?_, Nat.ble_eq.mp hcap_ok, fun w hw => ?_⟩
      · have heq := hdn.1 d hd
        rcases d with _ | _ | _ | _ | _ | d
        · exact le_of_eq heq
        · exact le_of_eq heq
        · exact le_of_eq heq
        · exact le_of_eq heq
        · exact le_of_eq heq
        · have := hcfg.hK_le; omega
      · -- Show `evalPoly K c.1 c.2 w / 2^K = evalPoly K t.pos t.neg (halfSub ax right w)`!
        have hc_eq : evalPoly cfg.K c.1 c.2 w = evalPoly cfg.K acc.1 acc.2 w := by
          unfold evalPoly
          refine Finset.sum_congr rfl fun s _ => ?_
          have hdiff : (slot c.1 s : ℝ) - (slot c.2 s : ℝ) =
              (slot acc.1 s : ℝ) - (slot acc.2 s : ℝ) := by
            rw [hc.2.2.1 s, hc.2.2.2 s]
            by_cases hle : slot acc.2 s ≤ slot acc.1 s
            · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_sub hle]; ring
            · have hge : slot acc.1 s ≤ slot acc.2 s := by omega
              rw [Nat.sub_eq_zero_of_le hge, Nat.cast_sub hge]; ring
          rw [hdiff]
        have heval_acc : evalPoly cfg.K acc.1 acc.2 w =
            (2 : ℝ) ^ cfg.K * evalPoly cfg.K t.pos t.neg (halfSub ax right w) := by
          rw [hacc.2.2.2.2.2 w]
          have h0 : evalPoly cfg.K 0 0 w = 0 := by
            unfold evalPoly; exact Finset.sum_eq_zero fun s _ => by simp [slot_zero]
          rw [h0, zero_add]
          have hfilt_eq : ∀ r,
              (Finset.range (mNSlots cfg.K)).filter
                (fun s => isValidSlot cfg.K s = true ∧ slotExp cfg.K s ax = r) =
              ((Finset.range (mNSlots cfg.K)).filter (fun s => isValidSlot cfg.K s = true)).filter
                (fun s => slotExp cfg.K s ax = r) := fun r => by
            ext s; simp [Finset.mem_filter, and_assoc]
          simp_rw [hfilt_eq]
          have hfib :
              ∑ r ∈ Finset.range (cfg.K + 1),
                ∑ s ∈ ((Finset.range (mNSlots cfg.K)).filter
                    (fun s => isValidSlot cfg.K s = true)).filter
                    (fun s => slotExp cfg.K s ax = r),
                  (((slot t.pos s : ℝ) - (slot t.neg s : ℝ)) / (SCALE : ℝ)) *
                    ((2 : ℝ) ^ cfg.K * monVal cfg.K s (halfSub ax right w)) =
              ∑ s ∈ (Finset.range (mNSlots cfg.K)).filter (fun s => isValidSlot cfg.K s = true),
                (((slot t.pos s : ℝ) - (slot t.neg s : ℝ)) / (SCALE : ℝ)) *
                  ((2 : ℝ) ^ cfg.K * monVal cfg.K s (halfSub ax right w)) := by
            refine Finset.sum_fiberwise_of_maps_to (fun s hs => ?_) _
            have hv := (Finset.mem_filter.mp hs).2
            have ⟨_, hsum⟩ := slot_decomp hv
            have hdK := ((isValidSlot_iff cfg.K s).mp hv).1
            have hexp_le : slotExp cfg.K s ax ≤ cfg.K := by fin_cases ax <;> omega
            exact Finset.mem_range.mpr (by omega)
          rw [hfib]
          unfold evalPoly
          rw [Finset.mul_sum]
          rw [← Finset.sum_subset
            (Finset.filter_subset (fun s => isValidSlot cfg.K s = true)
              (Finset.range (mNSlots cfg.K)))]
          · refine Finset.sum_congr rfl fun s _ => by ring
          · intro s hs hnf
            simp only [Finset.mem_filter, not_and] at hnf
            have hinv : isValidSlot cfg.K s = false := by
              cases hv : isValidSlot cfg.K s
              · rfl
              · exact absurd hv (hnf hs)
            simp [hvp s hinv, hvn s hinv]
        have hdiv_eq : evalPoly cfg.K c.1 c.2 w / (2 : ℝ) ^ cfg.K =
            evalPoly cfg.K t.pos t.neg (halfSub ax right w) := by
          rw [hc_eq, heval_acc, mul_div_cancel_left₀ _ (by positivity)]
        have hdisj_c : ∀ s, slot c.1 s = 0 ∨ slot c.2 s = 0 := fun s => by
          rw [hc.2.2.1 s, hc.2.2.2 s]; omega
        have hsh_err := (evalPoly_shift_err hcfg hK_lt_SW hcfg.hkeepK_lt hcfg.hkeepK
          hc.1 hc.2.1 hvp_c hvn_c hw).1 hdisj_c
        rw [hdiv_eq] at hsh_err
        have hhw : ∀ i, |halfSub ax right w i| ≤ 1 := by
          intro i; unfold halfSub; split_ifs
          · have hwi := abs_le.mp (hw i); rw [abs_le]
            cases right <;> constructor <;> linarith only [hwi.1, hwi.2]
          · exact hw i
        have hfw := hfe (halfSub ax right w) hhw
        rw [nat_add_eq, radReal_add]
        have htri : |f (halfSub ax right w) - evalPoly cfg.K pOut nOut w| ≤
            |f (halfSub ax right w) - evalPoly cfg.K t.pos t.neg (halfSub ax right w)| +
            |evalPoly cfg.K t.pos t.neg (halfSub ax right w) - evalPoly cfg.K pOut nOut w| := by
          have : f (halfSub ax right w) - evalPoly cfg.K pOut nOut w =
              (f (halfSub ax right w) - evalPoly cfg.K t.pos t.neg (halfSub ax right w)) +
              (evalPoly cfg.K t.pos t.neg (halfSub ax right w) - evalPoly cfg.K pOut nOut w) := by
            ring
          rw [this]; exact abs_add_le _ _
        linarith only [htri, hfw, hsh_err]
    · simp [hcap_ok, SwarTM.top] at hok
  · simp [h1, SwarTM.top] at hok

/-! #### 4.8 Multi-Degree `CertTreeSWAR` Verifier and Soundness -/

/-- Verify positivity of a `SwarTM` over `[-1, 1]^5` by recursive O(1) bitwise `restrictHalf`. -/
def verifyReuseSWAR (cfg : SwarCfg) (t : SwarTM) : PolyReuseTree → Bool
  | .leaf => t.isPos cfg
  | .split ax l r =>
      verifyReuseSWAR cfg (t.restrictHalf cfg ax false) l &&
      verifyReuseSWAR cfg (t.restrictHalf cfg ax true) r

theorem verifyReuseSWAR_sound {cfg : SwarCfg} (hcfg : cfg.Valid) (tree : PolyReuseTree) :
    ∀ {t : SwarTM} {f : (Fin 5 → ℝ) → ℝ}, t.Mem cfg f → verifyReuseSWAR cfg t tree = true →
      ∀ z : Fin 5 → ℝ, (∀ i, |z i| ≤ 1) → 0 < f z := by
  induction tree with
  | leaf =>
    intro t f ht hok z hz
    exact SwarTM.isPos_sound hcfg ht hok hz
  | split ax l r ihl ihr =>
    intro t f ht hok z hz
    simp only [verifyReuseSWAR, Bool.and_eq_true] at hok
    by_cases hneg : z ax ≤ 0
    · let w : Fin 5 → ℝ := fun i => if i = ax then 2 * z ax + 1 else z i
      have hw : ∀ i, |w i| ≤ 1 := by
        intro i; dsimp only [w]; split_ifs
        · have hzax := abs_le.mp (hz ax); rw [abs_le]
          exact ⟨by linarith only [hzax.1], by linarith only [hneg]⟩
        · exact hz i
      have hsub : halfSub ax false w = z := by
        funext i; unfold halfSub; dsimp only [w]
        by_cases hi : i = ax <;> simp [hi]
      have hpos := ihl (SwarTM.restrictHalf_sound hcfg ax false ht) hok.1 w hw
      simpa only [hsub] using hpos
    · have hpos_ax : 0 ≤ z ax := le_of_not_ge hneg
      let w : Fin 5 → ℝ := fun i => if i = ax then 2 * z ax - 1 else z i
      have hw : ∀ i, |w i| ≤ 1 := by
        intro i; dsimp only [w]; split_ifs
        · have hzax := abs_le.mp (hz ax); rw [abs_le]
          exact ⟨by linarith only [hpos_ax], by linarith only [hzax.2]⟩
        · exact hz i
      have hsub : halfSub ax true w = z := by
        funext i; unfold halfSub; dsimp only [w]
        by_cases hi : i = ax <;> simp [hi]
      have hpos := ihr (SwarTM.restrictHalf_sound hcfg ax true ht) hok.2 w hw
      simpa only [hsub] using hpos

/-- Multi-degree 5D branch-and-bound certificate tree supporting `MIv`-only fast cut leaves,
SWAR `TM2`/`TM3`/`TM4` polynomial-reuse subtrees (with mode tags), and midpoint/aligned splits. -/
inductive CertTreeSWAR where
  | leaf (tag : Nat) : CertTreeSWAR
  | reuse2 (mode : Nat) (sub : PolyReuseTree) : CertTreeSWAR
  | reuse3 (mode : Nat) (sub : PolyReuseTree) : CertTreeSWAR
  | reuse4 (mode : Nat) (sub : PolyReuseTree) : CertTreeSWAR
  | splitHalf (ax : Fin 5) (left right : CertTreeSWAR) : CertTreeSWAR
  | splitAt (ax : Fin 5) (mid : Nat) (left right : CertTreeSWAR) : CertTreeSWAR
  deriving Repr, DecidableEq

/-- Multi-degree certificate tree verifier: `leaf` runs zero-TM `MIv`-only fast cuts;
`reuse2/3/4` build one SWAR `K = 2/3/4` Taylor model and recurse with O(1) `restrictHalf`. -/
def verifyCertTreeSWAR
    (checkLeaf : Nat → Box5 → Bool)
    (buildTM : SwarCfg → Nat → Box5 → SwarTM)
    (B : Box5) : CertTreeSWAR → Bool
  | .leaf tag => checkLeaf tag B
  | .reuse2 mode sub => verifyReuseSWAR cfg2 (buildTM cfg2 mode B) sub
  | .reuse3 mode sub => verifyReuseSWAR cfg3 (buildTM cfg3 mode B) sub
  | .reuse4 mode sub => verifyReuseSWAR cfg4 (buildTM cfg4 mode B) sub
  | .splitHalf ax l r =>
      let (bl, br) := B.splitHalf ax
      verifyCertTreeSWAR checkLeaf buildTM bl l && verifyCertTreeSWAR checkLeaf buildTM br r
  | .splitAt ax mid l r =>
      let (bl, br) := B.splitAt ax mid
      verifyCertTreeSWAR checkLeaf buildTM bl l && verifyCertTreeSWAR checkLeaf buildTM br r

/-- Soundness of `verifyCertTreeSWAR` supporting dynamic per-box `sqrtSafe`/face-cut choice
via existential minorant `g`. -/
theorem verifyCertTreeSWAR_sound
    {P : (Fin 5 → ℝ) → Prop}
    {checkLeaf : Nat → Box5 → Bool}
    {buildTM : SwarCfg → Nat → Box5 → SwarTM}
    (hLeaf : ∀ tag B, checkLeaf tag B = true → ∀ x, B.Mem x → P x)
    (hTM : ∀ (cfg : SwarCfg), cfg.Valid → ∀ (mode : Nat) (B : Box5),
      ∃ g : (Fin 5 → ℝ) → ℝ,
        (buildTM cfg mode B).Mem cfg (fun z => g (B.affineMap z)) ∧
        (∀ x, B.Mem x → 0 < g x → P x))
    (tree : CertTreeSWAR) :
    ∀ B, verifyCertTreeSWAR checkLeaf buildTM B tree = true → ∀ x, B.Mem x → P x := by
  induction tree with
  | leaf tag =>
    intro B hok x hx
    exact hLeaf tag B hok x hx
  | reuse2 mode sub =>
    intro B hok x hx
    obtain ⟨g, hgM, hgP⟩ := hTM cfg2 cfg2_valid mode B
    obtain ⟨z, hz, hzx⟩ := Box5.exists_affine_preimage hx
    have hgt := verifyReuseSWAR_sound cfg2_valid sub hgM hok z hz
    rw [hzx] at hgt
    exact hgP x hx hgt
  | reuse3 mode sub =>
    intro B hok x hx
    obtain ⟨g, hgM, hgP⟩ := hTM cfg3 cfg3_valid mode B
    obtain ⟨z, hz, hzx⟩ := Box5.exists_affine_preimage hx
    have hgt := verifyReuseSWAR_sound cfg3_valid sub hgM hok z hz
    rw [hzx] at hgt
    exact hgP x hx hgt
  | reuse4 mode sub =>
    intro B hok x hx
    obtain ⟨g, hgM, hgP⟩ := hTM cfg4 cfg4_valid mode B
    obtain ⟨z, hz, hzx⟩ := Box5.exists_affine_preimage hx
    have hgt := verifyReuseSWAR_sound cfg4_valid sub hgM hok z hz
    rw [hzx] at hgt
    exact hgP x hx hgt
  | splitHalf ax l r ihl ihr =>
    intro B hok x hx
    simp only [verifyCertTreeSWAR, Bool.and_eq_true] at hok
    rcases B.mem_splitAt ax ((B.lo ax + B.hi ax) >>> 1) hx with hl | hr
    · exact ihl _ hok.1 x hl
    · exact ihr _ hok.2 x hr
  | splitAt ax mid l r ihl ihr =>
    intro B hok x hx
    simp only [verifyCertTreeSWAR, Bool.and_eq_true] at hok
    rcases B.mem_splitAt ax mid hx with hl | hr
    · exact ihl _ hok.1 x hl
    · exact ihr _ hok.2 x hr

/-! ### 5. Pure-Kernel Self-Test (`decide +kernel`, Zero Extra Axioms) -/

/-- End-to-end pure-kernel self-test exercising SWAR `cfg2`, `cfg3`, `cfg4`, `inv`, `invCube`,
`sqrtExact`, `sqrtSecant`, `sqrtSafe`, `restrictHalf`, and `verifyCertTreeSWAR`. -/
private def swarSelfTest : Bool :=
  let hi := BIAS + (SCALE >>> 2)
  let B : Box5 := ⟨BIAS, hi, BIAS, hi, BIAS, hi, BIAS, hi, BIAS, hi⟩
  let buildTM (cfg : SwarCfg) (mode : Nat) (box : Box5) : SwarTM :=
    let x0 := boxCoordSWAR cfg box 0
    let x1 := boxCoordSWAR cfg box 1
    let x2 := boxCoordSWAR cfg box 2
    let d := (SwarTM.const ONE).add cfg ((x0.sq cfg).add cfg (x1.sq cfg))
    if mode.beq 0 then
      let r := (SwarTM.const (BIAS + 2 * SCALE)).sub cfg (d.invCube cfg)
      r.add cfg (((x2.add cfg (SwarTM.const ONE)).sqrtExact cfg))
    else
      -- Test `sqrtSafe` + `sqrtSecant` down to `0` (`x0^2 + x1^2 ∈ [0, 1/8]`) + `inv`!
      let s0 := ((x0.sq cfg).add cfg (x1.sq cfg)).sqrtSafe cfg
      (d.inv cfg).add cfg s0
  let tree : CertTreeSWAR :=
    .splitHalf 0
      (.splitHalf 1 (.reuse2 0 .leaf) (.reuse3 0 (.split 2 .leaf .leaf)))
      (.reuse4 1 (.split 0 .leaf .leaf))
  verifyCertTreeSWAR (fun _ _ => false) buildTM B tree

theorem swarSelfTest_ok : swarSelfTest = true := by decide +kernel

end Protect4.TM5SWAR
