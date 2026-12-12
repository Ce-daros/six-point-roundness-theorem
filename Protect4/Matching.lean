import Mathlib

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Protect4

/-- A concrete three-dimensional vector used for the finite matching identity. -/
structure Vec3 where
  x : ℝ
  y : ℝ
  z : ℝ

instance : Sub Vec3 where
  sub a b := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩

@[simp] theorem sub_x (a b : Vec3) : (a - b).x = a.x - b.x := by
  cases a; cases b; rfl

@[simp] theorem sub_y (a b : Vec3) : (a - b).y = a.y - b.y := by
  cases a; cases b; rfl

@[simp] theorem sub_z (a b : Vec3) : (a - b).z = a.z - b.z := by
  cases a; cases b; rfl

/-- The scalar triple product, written polynomially for `ring`. -/
def det3 (a b c : Vec3) : ℝ :=
  a.x * (b.y * c.z - b.z * c.y) -
    a.y * (b.x * c.z - b.z * c.x) +
    a.z * (b.x * c.y - b.y * c.x)

/-- Oriented volume determinant of the tetrahedron with vertices `a,b,c,d`. -/
def tetDet (a b c d : Vec3) : ℝ := det3 (b - a) (c - a) (d - a)

/-- The sum of squares of the 15 perfect-matching determinants. -/
def matchingSqSum (x0 x1 x2 x3 x4 x5 : Vec3) : ℝ :=
  det3 (x0 - x1) (x2 - x3) (x4 - x5) ^ 2 +
  det3 (x0 - x1) (x2 - x4) (x3 - x5) ^ 2 +
  det3 (x0 - x1) (x2 - x5) (x3 - x4) ^ 2 +
  det3 (x0 - x2) (x1 - x3) (x4 - x5) ^ 2 +
  det3 (x0 - x2) (x1 - x4) (x3 - x5) ^ 2 +
  det3 (x0 - x2) (x1 - x5) (x3 - x4) ^ 2 +
  det3 (x0 - x3) (x1 - x2) (x4 - x5) ^ 2 +
  det3 (x0 - x3) (x1 - x4) (x2 - x5) ^ 2 +
  det3 (x0 - x3) (x1 - x5) (x2 - x4) ^ 2 +
  det3 (x0 - x4) (x1 - x2) (x3 - x5) ^ 2 +
  det3 (x0 - x4) (x1 - x3) (x2 - x5) ^ 2 +
  det3 (x0 - x4) (x1 - x5) (x2 - x3) ^ 2 +
  det3 (x0 - x5) (x1 - x2) (x3 - x4) ^ 2 +
  det3 (x0 - x5) (x1 - x3) (x2 - x4) ^ 2 +
  det3 (x0 - x5) (x1 - x4) (x2 - x3) ^ 2

/-- The sum of squares of the 15 tetrahedral determinants. -/
def tetraSqSum (x0 x1 x2 x3 x4 x5 : Vec3) : ℝ :=
  tetDet x0 x1 x2 x3 ^ 2 +
  tetDet x0 x1 x2 x4 ^ 2 +
  tetDet x0 x1 x2 x5 ^ 2 +
  tetDet x0 x1 x3 x4 ^ 2 +
  tetDet x0 x1 x3 x5 ^ 2 +
  tetDet x0 x1 x4 x5 ^ 2 +
  tetDet x0 x2 x3 x4 ^ 2 +
  tetDet x0 x2 x3 x5 ^ 2 +
  tetDet x0 x2 x4 x5 ^ 2 +
  tetDet x0 x3 x4 x5 ^ 2 +
  tetDet x1 x2 x3 x4 ^ 2 +
  tetDet x1 x2 x3 x5 ^ 2 +
  tetDet x1 x2 x4 x5 ^ 2 +
  tetDet x1 x3 x4 x5 ^ 2 +
  tetDet x2 x3 x4 x5 ^ 2

/-!  The four-sign square identity behind the matched-pair expansion.

If a determinant attached to a matched pair has the form
`2 (A + σ B + τ C + σ τ E)`, summing over the four signs removes all
mixed terms.  This is the exact algebraic part of the antipodalisation
calculation and is independent of the geometric interpretation of `A`,
`B`, `C`, and `E`.
-/

theorem signed_four_square_identity (A B C E : ℝ) :
    (2 * (A + B + C + E)) ^ 2 +
      (2 * (A + B - C - E)) ^ 2 +
      (2 * (A - B + C - E)) ^ 2 +
      (2 * (A - B - C + E)) ^ 2 =
      16 * (A ^ 2 + B ^ 2 + C ^ 2 + E ^ 2) := by
  ring

theorem tetraSqSum_nonneg (x0 x1 x2 x3 x4 x5 : Vec3) :
    0 ≤ tetraSqSum x0 x1 x2 x3 x4 x5 := by
  unfold tetraSqSum
  positivity

theorem matchingSqSum_nonneg (x0 x1 x2 x3 x4 x5 : Vec3) :
    0 ≤ matchingSqSum x0 x1 x2 x3 x4 x5 := by
  unfold matchingSqSum
  positivity

/-- A finite Plücker-type identity.  Summing over the 15 perfect matchings
of six labelled points gives twice the sum over the 15 four-subsets. -/
theorem matchingSqSum_eq_two_tetraSqSum (x0 x1 x2 x3 x4 x5 : Vec3) :
    matchingSqSum x0 x1 x2 x3 x4 x5 = 2 * tetraSqSum x0 x1 x2 x3 x4 x5 := by
  simp [matchingSqSum, tetraSqSum, tetDet, det3]
  ring_nf

end Protect4
