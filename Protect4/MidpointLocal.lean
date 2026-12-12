import Protect4.MidpointAssembly
import Protect4.MidpointQuadratics

/-! Exact target for the order-two remainder estimates at the two equality points.
The coordinates in the quadratic forms are scaled to a unit cube. -/
namespace Protect4.Midpoint

def norm2 (z : Point) : ℝ := z 0^2 + z 1^2 + z 2^2 + z 3^2 + z 4^2

def shift (square : Bool) (z : Point) : Point :=
  ![65536*z 0, 65536*z 1, 65536*z 2, 65536*z 3, 65536*(z 4 - if square then 1 else 0)]

def near (square : Bool) (z : Point) : Prop := ∀ i, |shift square z i| ≤ 1

def quad (square : Bool) (z : Point) : ℝ :=
  let u := z 0
  let v := z 1
  let t := z 2
  let s := z 3
  let w := z 4
  if square then
    21854208 * u^2 + 160583168 * v^2 + 41706496 * v*w +
    89019392 * t^2 - 156185088 * t*s + 89019392 * s^2 + 10037248 * w^2
  else
    27170007 * u^2 + 39121461 * u*v - 27700976 * u*w +
    27170007 * v^2 - 27698986 * v*w +
    39886954 * t^2 - 72550493 * t*s + 39886954 * s^2 + 12558954 * w^2

def budget (square : Bool) : ℝ := if square then 1124736 else 2683129

theorem quad_bound (square : Bool) (z : Point) :
    (budget square + 1) * norm2 z ≤ quad square z := by
  cases square
  · norm_num [budget]
    exact orthogonal_bound (z 0) (z 1) (z 2) (z 3) (z 4)
  · norm_num [budget]
    exact square_bound (z 0) (z 1) (z 2) (z 3) (z 4)

private theorem shifted_pos {z : Point} (hc : ¬center z) (b : Bool) :
    0 < norm2 (shift b z) := by
  by_contra! hn
  apply hc
  let p := shift b z
  have hp : norm2 p ≤ 0 := hn
  unfold norm2 at hp
  have hz (i : Fin 5) : p i = 0 := by
    fin_cases i <;> dsimp <;> nlinarith only [hp, sq_nonneg (p 0), sq_nonneg (p 1),
      sq_nonneg (p 2), sq_nonneg (p 3), sq_nonneg (p 4)]
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  have h3 := hz 3
  have h4 := hz 4
  cases b <;> norm_num [p,shift] at h0 h1 h2 h3 h4 <;>
    simp [center,h0,h1,h2,h3,h4]
  exact Or.inr (sub_eq_zero.mp h4)

/-- This bound still has to be certified. A bound with the squared maximum
norm in place of norm2 also suffices since the budget is positive. -/
def RemainderBound (b : Bool) : Prop :=
  ∀ z : Point, near b z →
    quad b (shift b z) - budget b * norm2 (shift b z) ≤ 2^56 * residual z

set_option maxHeartbeats 1500000
attribute [local irreducible] residual phi4 chart tetScore

theorem local_sound {b : Bool} (h : RemainderBound b) {z : Point} (hz : near b z) :
    GoalAt z := by
  intro hd hc
  have hp := shifted_pos hc b
  have hq := quad_bound b (shift b z)
  have hr := h z hz
  have hf : 0 < residual z := by linarith only [hp,hq,hr]
  exact of_residual hf hd hc

end Protect4.Midpoint
