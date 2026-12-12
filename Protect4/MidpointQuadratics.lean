import Mathlib

/-! Exact local quadratic bounds for the two rows printed by scripts/four_point.cpp.
The variables here are normalized to the unit cube. Coefficients are in units of 2⁻⁵⁶.
Each multiplier on the left exceeds the corresponding error budget by one. -/

namespace Protect4.Midpoint

theorem orthogonal_bound (u v t s w : ℝ) :
    2683130 * (u^2 + v^2 + t^2 + s^2 + w^2) ≤
      27170007 * u^2 + 39121461 * u*v - 27700976 * u*w +
      27170007 * v^2 - 27698986 * v*w +
      39886954 * t^2 - 72550493 * t*s + 39886954 * s^2 + 12558954 * w^2 := by
  nlinarith only [sq_nonneg (8*(u+v) - 5*w), sq_nonneg (u+v-w),
    sq_nonneg (u-v-w), sq_nonneg (u+v), sq_nonneg (u-v), sq_nonneg w,
    sq_nonneg (t-s), sq_nonneg t, sq_nonneg s]

theorem square_bound (u v t s w : ℝ) :
    1124737 * (u^2 + v^2 + t^2 + s^2 + w^2) ≤
      21854208 * u^2 + 160583168 * v^2 + 41706496 * v*w +
      89019392 * t^2 - 156185088 * t*s + 89019392 * s^2 + 10037248 * w^2 := by
  nlinarith only [sq_nonneg (8*v+w), sq_nonneg (v+w), sq_nonneg (t-s),
    sq_nonneg u, sq_nonneg v, sq_nonneg t, sq_nonneg s, sq_nonneg w]

end Protect4.Midpoint
