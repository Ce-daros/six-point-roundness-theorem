import Protect4.MidpointEvaluator

namespace Protect4.Midpoint
open TM5
noncomputable section

/-- The closed depth-36 box of the integer cover containing (0,0,0,0,1/4)
when a tie at a dyadic split is sent to the right. -/
def leaf : Box5 :=
  let a := BIAS + SCALE / 128
  let b := BIAS + SCALE / 64
  let c := BIAS + SCALE / 4
  ⟨ZERO,a,ZERO,a,ZERO,b,ZERO,b,c,c + SCALE / 64⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem leaf_verified : Eval.positive TM2_5 leaf = true := by
  decide +kernel

attribute [local irreducible] phi4 tetScore chart

theorem leaf_strict (z : Point) (hz : leaf.Mem z) :
    score (points z) < majorant (points z) := by
  have h := Eval.positive_sound leaf_verified z hz
  unfold residual majorant area volume6 at h
  exact tetScore_lt_of_cubic_area_residual (tetDoubleArea_nonneg (points z 0) (points z 1)
    (points z 2) (points z 3)) le_rfl h

end
end Protect4.Midpoint
