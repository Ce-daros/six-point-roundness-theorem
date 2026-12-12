import Protect4.WideFast

namespace Protect4.Midpoint.High
open Wide
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The first depth-98 residual leaf in the midpoint tree, in preorder. -/
def deepBox : Box5 :=
  let axes : List (Fin 5) := [0,1,3,4] ++ (List.replicate 18 [0,1,2,3,4]).flatten ++ [0,1,2,3]
  WideBulk.shardBox axes root 17251293450686589637303908024

private theorem deep_verified : Fast.run 5 deepBox = true := by decide +kernel

attribute [local irreducible] MIv.isPos TM2_5.bound Eval.residualModel residual GoalAt

theorem strict_of_run {B : Box5} (h : Fast.run 5 B = true) (z : Point) (hz : B.Mem z) :
    GoalAt z := by
  have hp : Eval.positive TM2_5 B = true := (Fast.correct 5 B).symm.trans h
  exact of_residual (Eval.positive_sound hp z hz)

theorem deep_strict (z : Point) (hz : deepBox.Mem z) : GoalAt z :=
  strict_of_run deep_verified z hz

end Protect4.Midpoint.High
