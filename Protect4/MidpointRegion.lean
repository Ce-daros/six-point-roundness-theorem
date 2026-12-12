import Protect4.MidpointEvaluator

/-! A depth-30 subtree of the external cover. Each small subtree is checked
separately so that the kernel can release its reduction cache in between. -/
namespace Protect4.Midpoint
open TM5
noncomputable section

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- [0,1/64] × [0,1/32]³ × [1/4,9/32]. -/
def region : Box5 :=
  let a := BIAS + SCALE / 64
  let b := BIAS + SCALE / 32
  let c := BIAS + SCALE / 4
  ⟨ZERO,a,ZERO,b,ZERO,b,ZERO,b,c,c + SCALE / 32⟩

private def part (i : Nat) := Bulk.shardBox [1,2,3] region i

private def checkResidual (_ : Nat) (B : Box5) : Bool := Eval.positive TM2_5 B

private def cert : Nat → ByteArray
  | 0 => ⟨#[4,0,1,5,5,5,0,5,5]⟩
  | 1 => ⟨#[4,0,1,5,5,1,5,5,0,5,5]⟩
  | 2 => ⟨#[4,0,1,5,5,1,5,5,0,5,5]⟩
  | 3 => ⟨#[4,0,1,5,5,1,5,5,0,5,5]⟩
  | 4 => ⟨#[4,0,5,5,0,5,5]⟩
  | 5 => ⟨#[4,0,1,5,5,1,5,5,0,5,5]⟩
  | 6 => ⟨#[4,0,1,5,5,1,5,5,0,5,5]⟩
  | 7 => ⟨#[4,0,1,5,5,1,5,5,0,5,5]⟩
  | _ => ByteArray.empty

private theorem verified0 : Bulk.verify checkResidual (cert 0) 8 (part 0) = true := by
  decide +kernel

private theorem verified1 : Bulk.verify checkResidual (cert 1) 8 (part 1) = true := by
  decide +kernel

private theorem verified2 : Bulk.verify checkResidual (cert 2) 8 (part 2) = true := by
  decide +kernel

private theorem verified3 : Bulk.verify checkResidual (cert 3) 8 (part 3) = true := by
  decide +kernel

private theorem verified4 : Bulk.verify checkResidual (cert 4) 8 (part 4) = true := by
  decide +kernel

private theorem verified5 : Bulk.verify checkResidual (cert 5) 8 (part 5) = true := by
  decide +kernel

private theorem verified6 : Bulk.verify checkResidual (cert 6) 8 (part 6) = true := by
  decide +kernel

private theorem verified7 : Bulk.verify checkResidual (cert 7) 8 (part 7) = true := by
  decide +kernel

private theorem verified (i : Nat) (hi : i < 8) :
    Bulk.verify checkResidual (cert i) 8 (part i) = true := by
  interval_cases i
  · exact verified0
  · exact verified1
  · exact verified2
  · exact verified3
  · exact verified4
  · exact verified5
  · exact verified6
  · exact verified7

attribute [local irreducible] residual phi4 chart tetScore

theorem region_positive (z : Point) (hz : region.Mem z) : 0 < residual z := by
  obtain ⟨i,hi,hz'⟩ := Bulk.exists_mem_shard [1,2,3] hz
  exact Bulk.verify_sound (P := fun x => 0 < residual x)
    (fun _ _ h => Eval.positive_sound (M := TM2_5) h) (verified i hi) z hz'

theorem region_strict (z : Point) (hz : region.Mem z) :
    score (points z) < majorant (points z) := by
  have h := region_positive z hz
  unfold residual majorant area volume6 at h
  exact tetScore_lt_of_cubic_area_residual (tetDoubleArea_nonneg (points z 0) (points z 1)
    (points z 2) (points z 3)) le_rfl h

end
end Protect4.Midpoint
