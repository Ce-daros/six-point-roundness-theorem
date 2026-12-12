import Protect4.ConjectureAssembly
import Protect4.LocalMinorant
import Protect4.PhiHorner

/-! The local positivity problems on the southern chart, centered at the two
octahedral tetrahedra. In each case `minorantArea` approximates the sum of
the four double face areas from below. -/

namespace Protect4.ChartCertificate

/-- The local coordinates are centered at the square when `atT0` is true. -/
noncomputable def points (atT0 : Bool) (x : Fin 5 → ℝ) : Fin 4 → Vec3 :=
  chart5S (x 0) (x 1) (x 2) (if atT0 then -1 + x 3 else x 3) (x 4)

/-- Squared double area, before taking the square root. -/
def faceSq (a b c : Vec3) : ℝ := ((b - a).cross (c - a)).normSq

/-- The shared degree-four area minorant in the square chart. -/
noncomputable def areaPoly (t : ℝ) : ℝ :=
  t * (areaC0 + t * (areaC1 + t * (areaC2 + t * areaC3)))

noncomputable def minorantArea (atT0 : Bool) (P : Fin 4 → Vec3) : ℝ :=
  let f1 := faceSq (P 0) (P 1) (P 2)
  let f2 := faceSq (P 0) (P 1) (P 3)
  let f3 := faceSq (P 0) (P 2) (P 3)
  let f4 := faceSq (P 1) (P 2) (P 3)
  if atT0 then areaPoly f1 + areaPoly f2 + areaPoly f3 + areaPoly f4
  else P4 f1 / 2 + P4 f2 / 2 + (1 / Real.sqrt 3) * (P3 f3 + P3 f4)

noncomputable def localObjective (atT0 : Bool) (x : Fin 5 → ℝ) : ℝ :=
  let P := points atT0 x
  phi4 (P 0) (P 1) (P 2) (P 3) * (minorantArea atT0 P) ^ 3 -
    (tetDet (P 0) (P 1) (P 2) (P 3)) ^ 2

end Protect4.ChartCertificate
