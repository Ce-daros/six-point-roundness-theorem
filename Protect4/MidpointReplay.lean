import Protect4.MidpointEvaluator
import Protect4.MidpointLocal

/-! Bytecode leaf semantics for the longest-edge cover. A hint only selects
an inequality. Its validity is recomputed on the full box. -/
namespace Protect4.Midpoint
open Bulk TM5 Eval
noncomputable section

set_option maxHeartbeats 1000000
attribute [local irreducible] phi4 tetScore
set_option maxRecDepth 8000
variable {B : Box5} {M : Type} [Backend M]

/-- A check may also defer a point to one of the two local Taylor estimates. -/
def Covered (z : Point) : Prop := near false z ∨ near true z ∨ GoalAt z

section Basic
attribute [local irreducible] GoalAt

structure Check (B : Box5) where
  ok : Bool
  sound : ok = true → ∀ z, B.Mem z → Covered z

private def strict {f : Point → ℝ} (v : Model M (fun z => f (B.affineMap z)))
    (h : ∀ z, 0 < f z → GoalAt z) : Check B :=
  ⟨v.bound.isPos, by
    intro hv z hz
    obtain ⟨y,hy,he⟩ := B.exists_affine_preimage hz
    have hp : 0 < f (B.affineMap y) := MIv.isPos_sound (v.bound_mem hy) hv
    rw [he] at hp
    exact Or.inr (Or.inr (h z hp))⟩

private def both {f g : Point → ℝ} (v : Model M (fun z => f (B.affineMap z)))
    (w : Model M (fun z => g (B.affineMap z)))
    (h : ∀ z, 0 < f z → 0 < g z → GoalAt z) : Check B :=
  ⟨v.bound.isPos && w.bound.isPos, by
    intro hv z hz
    simp only [Bool.and_eq_true] at hv
    obtain ⟨h₁,h₂⟩ := hv
    obtain ⟨y,hy,he⟩ := B.exists_affine_preimage hz
    have hp : 0 < f (B.affineMap y) := MIv.isPos_sound (v.bound_mem hy) h₁
    have hq : 0 < g (B.affineMap y) := MIv.isPos_sound (w.bound_mem hy) h₂
    rw [he] at hp hq
    exact Or.inr (Or.inr (h z hp hq))⟩

end Basic

private def localBox (square : Bool) : Box5 :=
  let r := SCALE / 65536
  let a := ZERO - r
  let b := ZERO + r
  let c := if square then ONE else ZERO
  ⟨a,b,a,b,a,b,a,b,c-r,c+r⟩

private def inside (A B : Box5) : Bool :=
  (List.finRange 5).all fun i => (A.lo i).ble (B.lo i) && (B.hi i).ble (A.hi i)

private theorem inside_sound {A : Box5} {z : Point} (h : inside A B = true)
    (hz : B.Mem z) : A.Mem z := by
  intro i
  have hi := List.all_eq_true.mp h i (by simp)
  simp only [Bool.and_eq_true] at hi
  obtain ⟨hl,hh⟩ := hi
  exact ⟨(toReal_mono (Nat.ble_eq.mp hl)).trans (hz i).1,
    (hz i).2.trans (toReal_mono (Nat.ble_eq.mp hh))⟩

private theorem near_of_mem {b : Bool} {z : Point} (hz : (localBox b).Mem z) : near b z := by
  intro i
  have hi := hz i
  rw [abs_le]
  cases b <;> fin_cases i <;>
    norm_num [localBox, Box5.lo, Box5.hi, shift, abs_le, SCALE, ZERO, ONE, toReal, BIAS] at hi ⊢ <;>
    constructor <;> linarith

private def localCheck (b : Bool) (B : Box5) : Check B :=
  ⟨inside (localBox b) B, by
    intro h z hz
    have hn := near_of_mem (inside_sound h hz)
    cases b
    · exact Or.inl hn
    · exact Or.inr (Or.inl hn)⟩

private def K (z : Point) := height (z 0) (z 1)
private theorem k_sq (z : Point) : 0 ≤ 1 - K z ^ 2 := by
  have h := chart_unit (z 0) (z 1) (z 2) (z 3) (z 4) 0
  change (points z 0).x ^ 2 + (points z 0).y ^ 2 + K z ^ 2 = 1 at h
  linarith only [h, sq_nonneg (points z 0).x, sq_nonneg (points z 0).y]

private def edgeCheck (i j : Fin 4) (a : V M (image B 0)) (b : V M (image B 1))
    (c : V M (image B i)) (d : V M (image B j))
    (hle : ∀ p, Longest p → (p 0).dot (p 1) ≤ (p i).dot (p j)) : Check B :=
  strict (f := fun z => (points z 0).dot (points z 1) - (points z i).dot (points z j))
    ((a.dot b).sub (c.dot d)) (by
      rintro z hp ⟨_,_,_,_,_,hL⟩ _
      exact (not_lt_of_ge (hle (points z) hL) (sub_pos.mp hp)).elim)

/-- A nearly collapsed face may have a singular square-root derivative.
For the area cut, taking the square root of its whole interval suffices. -/
private def faceRange {a b c : Eval.Vec} (p : V M a) (q : V M b) (r : V M c) :
    Model M (fun z => faceDoubleArea (a z) (b z) (c z)) :=
  let v := (q.sub p).cross (r.sub p)
  let F := (v.x.sq.add v.y.sq).add v.z.sq
  ⟨Backend.fromIv F.bound.sqrt, Backend.fromIv_sound
    (fun z hz => MIv.sqrt_sound (F.bound_mem hz)
      (normSq_nonneg (((b z) - (a z)).cross ((c z) - (a z)))))⟩

private def areaRange {a b c d : Eval.Vec} (p : V M a) (q : V M b) (r : V M c) (l : V M d) :
    Model M (fun z => tetDoubleArea (a z) (b z) (c z) (d z)) :=
  (((faceRange p q r).add (faceRange p q l)).add (faceRange p r l)).add (faceRange q r l)

private def alternative (x y : Check B) : Check B :=
  ⟨x.ok || y.ok, by
    intro h
    simp only [Bool.or_eq_true] at h
    exact h.elim x.sound y.sound⟩

section Cuts
attribute [local irreducible] majorant area chart

private def areaCheck (k : Model M (fun z => K (B.affineMap z)))
    (p : Model M (fun z => majorant (points (B.affineMap z))))
    (n : Model M (fun z => area (points (B.affineMap z)))) : Check B :=
  both (f := K) (g := fun z => 432 * K z ^ 2 * majorant (points z) - area (points z))
    k ((((k.sq.times 432).mul p).sub n).cast (by intro; norm_num))
    (fun _ hk h => of_area hk (sub_pos.mp h))

private def diamCheck (k : Model M (fun z => K (B.affineMap z)))
    (p : Model M (fun z => majorant (points (B.affineMap z)))) : Check B :=
  let r := (Eval.one.sub k.sq).sqrt (fun z _ => k_sq (B.affineMap z))
  both (f := fun z => 1 - 2 * K z ^ 2)
    (g := fun z => 100 * majorant (points z) * Real.sqrt (1 - K z ^ 2) - K z)
    ((Eval.one.sub (k.sq.times 2)).cast (by intro; norm_num))
    ((((p.times 100).mul r).sub k).cast (by intro; norm_num))
    (fun z h₁ h₂ => of_diameter (K := K z) le_rfl (sub_pos.mp h₁).le (sub_pos.mp h₂))

end Cuts

/-- Tags 0–4 split axes. Tags 5–7 certify residual, area or diameter.
Tags 8–14 exclude the domain. Tags 15–16 select the two local boxes. -/
def evaluate (M : Type) [Backend M] (tag : Nat) (B : Box5) : Check B :=
  let u := Model.coord M B 0
  let v := Model.coord M B 1
  let t := Model.coord M B 2
  let s := Model.coord M B 3
  let w := Model.coord M B 4
  let x := horiz u u v
  let y := horiz v u v
  let k := vertical u v
  let a : V M (image B 0) := ⟨x,y,k⟩
  let b : V M (image B 1) := ⟨x,y,k.neg⟩
  let c : V M (image B 2) := ⟨cosM t,Eval.zero,sinM t⟩
  let d : V M (image B 3) :=
    ⟨(cosM s).neg.mul (sinM w), (cosM s).mul (cosM w), sinM s⟩
  match tag with
  | 5 => strict (B := B) (f := residual) (residualModel M B) (fun _ => of_residual)
  | 6 => alternative (areaCheck (B := B) k (a.phi b c d) (areaRange a b c d))
      (areaCheck (B := B) k (a.phi b c d) (a.area b c d))
  | 7 => diamCheck (B := B) k (a.phi b c d)
  | 8 => strict (B := B) (f := fun z => z 0 ^ 2 + z 1 ^ 2 - 1)
      ((u.sq.add v.sq).sub Eval.one) (fun _ h hd => (not_lt_of_ge hd.1 (sub_pos.mp h)).elim)
  | 9 => strict (B := B) (f := fun z => z 3 - z 2) (s.sub t) (by
      rintro z h ⟨_,_,_,hs,_,_⟩ _
      exact (not_lt_of_ge ((le_abs_self _).trans hs) (sub_pos.mp h)).elim)
  | 10 => strict (B := B) (f := fun z => -z 3 - z 2) (s.neg.sub t) (by
      rintro z h ⟨_,_,_,hs,_,_⟩ _
      exact (not_lt_of_ge ((neg_le_abs _).trans hs) (sub_pos.mp h)).elim)
  | 11 => edgeCheck (B := B) 1 2 a b b c (fun _ h => h.2.2.1)
  | 12 => edgeCheck (B := B) 0 3 a b a d (fun _ h => h.2.1)
  | 13 => edgeCheck (B := B) 1 3 a b b d (fun _ h => h.2.2.2.1)
  | 14 => edgeCheck (B := B) 2 3 a b c d (fun _ h => h.2.2.2.2)
  | 15 => localCheck false B
  | 16 => localCheck true B
  | _ => ⟨false, by simp⟩

def check (tag : Nat) (B : Box5) := (evaluate TM2_5 tag B).ok

theorem covered_of_verify {bytes : ByteArray} {depth : Nat}
    (h : Bulk.verify check bytes depth B = true) : ∀ z, B.Mem z → Covered z :=
  Bulk.verify_sound (fun tag box => (evaluate TM2_5 tag box).sound) h

attribute [local irreducible] GoalAt

theorem conjecture_of_parts (localBounds : ∀ b, RemainderBound b)
    (cover : ∀ z, root.Mem z → Covered z) : Protect4Conjecture := by
  apply protect4Conjecture_of_four_point
  apply four_point_of_cover
  intro z hz
  rcases cover z hz with hn | hn | h
  · exact local_sound (localBounds false) hn
  · exact local_sound (localBounds true) hn
  · exact h

/-- Final reduction with a fixed leaf checker, allowing separate shards. -/
theorem conjecture_of_shards (localBounds : ∀ b, RemainderBound b)
    (axes : List (Fin 5)) (certs : Nat → ByteArray) (depth : Nat)
    (h : ∀ i < 2^axes.length,
      Bulk.verify check (certs i) depth (Bulk.shardBox axes root i) = true) :
    Protect4Conjecture := by
  apply conjecture_of_parts localBounds
  intro z hz
  obtain ⟨i,hi,hz'⟩ := Bulk.exists_mem_shard axes hz
  exact covered_of_verify (h i hi) z hz'

end
end Protect4.Midpoint
