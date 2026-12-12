import Protect4.TM5Kernel
import Protect4.PhiHorner

/-! A common interface for evaluating expressions on a five-dimensional box.
The function index is erased when the checker runs. -/

namespace Protect4.Bulk
open TM5

abbrev Point := Fin 5 → ℝ
abbrev Scalar := Point → ℝ
abbrev InCube (z : Point) := ∀ i, |z i| ≤ 1

class Backend (M : Type) where
  Mem : M → Scalar → Prop
  const : Nat → M
  fromIv : MIv → M
  coord : Box5 → Fin 5 → M
  neg : M → M
  add : M → M → M
  sub : M → M → M
  mul : M → M → M
  scale : Nat → M → M
  sq : M → M
  inv : M → M
  invCube : M → M
  sqrt : M → M
  bound : M → MIv
  const_sound (k) : Mem (const k) (fun _ => toReal k)
  fromIv_sound {I f} : (∀ z, InCube z → I.Mem (f z)) → Mem (fromIv I) f
  coord_sound (B i) : Mem (coord B i) (fun z => B.affineMap z i)
  neg_sound {x f} : Mem x f → Mem (neg x) (fun z => -f z)
  add_sound {x y f g} : Mem x f → Mem y g → Mem (add x y) (fun z => f z + g z)
  sub_sound {x y f g} : Mem x f → Mem y g → Mem (sub x y) (fun z => f z - g z)
  mul_sound {x y f g} : Mem x f → Mem y g → Mem (mul x y) (fun z => f z * g z)
  scale_sound (k) {x f} : Mem x f → Mem (scale k x) (fun z => toReal k * f z)
  sq_sound {x f} : Mem x f → Mem (sq x) (fun z => f z ^ 2)
  inv_sound {x f} : Mem x f → Mem (inv x) (fun z => (f z)⁻¹)
  invCube_sound {x f} : Mem x f → Mem (invCube x) (fun z => (f z)⁻¹ ^ 3)
  sqrt_sound {x f} : Mem x f → (∀ z, InCube z → 0 ≤ f z) → Mem (sqrt x) (fun z => Real.sqrt (f z))
  bound_sound {x f} : Mem x f → ∀ {z}, InCube z → (bound x).Mem (f z)

instance : Backend TM2_5 where
  Mem := TM2_5.Mem
  const := TM2_5.const
  const_sound := TM2_5.const_sound
  fromIv := TM2_5.fromIv
  fromIv_sound := TM2_5.fromIv_sound
  coord := Box5.coordTM2
  coord_sound := Box5.coordTM2_sound
  neg := TM2_5.neg
  neg_sound := TM2_5.neg_sound
  add := TM2_5.add
  add_sound := TM2_5.add_sound
  sub := TM2_5.sub
  sub_sound := TM2_5.sub_sound
  mul := TM2_5.mul
  mul_sound := TM2_5.mul_sound
  scale := TM2_5.scale
  scale_sound := TM2_5.scale_sound
  sq := TM2_5.sq
  sq_sound := TM2_5.sq_sound
  inv := TM2_5.inv
  inv_sound := TM2_5.inv_sound
  invCube := TM2_5.invCube
  invCube_sound := TM2_5.invCube_sound
  sqrt := TM2_5.sqrtExact
  sqrt_sound := TM2_5.sqrtExact_sound
  bound := TM2_5.bound
  bound_sound := TM2_5.bound_sound

instance : Backend TM3_5 where
  Mem := TM3_5.Mem
  const := TM3_5.const
  const_sound := TM3_5.const_sound
  fromIv := TM3_5.fromIv
  fromIv_sound := TM3_5.fromIv_sound
  coord := Box5.coordTM3
  coord_sound := Box5.coordTM3_sound
  neg := TM3_5.neg
  neg_sound := TM3_5.neg_sound
  add := TM3_5.add
  add_sound := TM3_5.add_sound
  sub := TM3_5.sub
  sub_sound := TM3_5.sub_sound
  mul := TM3_5.mul
  mul_sound := TM3_5.mul_sound
  scale := TM3_5.scale
  scale_sound := TM3_5.scale_sound
  sq := TM3_5.sq
  sq_sound := TM3_5.sq_sound
  inv := TM3_5.inv
  inv_sound := TM3_5.inv_sound
  invCube := TM3_5.invCube
  invCube_sound := TM3_5.invCube_sound
  sqrt := TM3_5.sqrtExact
  sqrt_sound := TM3_5.sqrtExact_sound
  bound := TM3_5.bound
  bound_sound := TM3_5.bound_sound

structure Model (M : Type) [Backend M] (f : Scalar) where
  raw : M
  sound : Backend.Mem raw f

namespace Model

variable {M : Type} [Backend M] {f g : Scalar}

@[inline] def cast (v : Model M f) (e : ∀ z, f z = g z) : Model M g :=
  ⟨v.raw, funext e ▸ v.sound⟩

@[inline] def coord (M : Type) [Backend M] (B : Box5) (i : Fin 5) :
    Model M (fun z => B.affineMap z i) :=
  ⟨Backend.coord B i, Backend.coord_sound B i⟩

@[inline] def number (k : Nat) (q : ℝ) (e : toReal k = q) : Model M (fun _ => q) :=
  ⟨Backend.const k, e ▸ Backend.const_sound k⟩

@[inline] def fromIv (I : MIv) (q : ℝ) (hq : I.Mem q) : Model M (fun _ => q) :=
  ⟨Backend.fromIv I, Backend.fromIv_sound (fun _ _ => hq)⟩

@[inline] def neg (x : Model M f) : Model M (fun z => -f z) :=
  ⟨Backend.neg x.raw, Backend.neg_sound x.sound⟩

@[inline] def add (x : Model M f) (y : Model M g) : Model M (fun z => f z + g z) :=
  ⟨Backend.add x.raw y.raw, Backend.add_sound x.sound y.sound⟩

@[inline] def sub (x : Model M f) (y : Model M g) : Model M (fun z => f z - g z) :=
  ⟨Backend.sub x.raw y.raw, Backend.sub_sound x.sound y.sound⟩

@[inline] def mul (x : Model M f) (y : Model M g) : Model M (fun z => f z * g z) :=
  ⟨Backend.mul x.raw y.raw, Backend.mul_sound x.sound y.sound⟩

@[inline] def scale (x : Model M f) (k : Nat) (q : ℝ) (e : toReal k = q) :
    Model M (fun z => q * f z) :=
  ⟨Backend.scale k x.raw, e ▸ Backend.scale_sound k x.sound⟩

@[inline] def sq (x : Model M f) : Model M (fun z => f z ^ 2) :=
  ⟨Backend.sq x.raw, Backend.sq_sound x.sound⟩

@[inline] def inv (x : Model M f) : Model M (fun z => (f z)⁻¹) :=
  ⟨Backend.inv x.raw, Backend.inv_sound x.sound⟩

@[inline] def invCube (x : Model M f) : Model M (fun z => (f z)⁻¹ ^ 3) :=
  ⟨Backend.invCube x.raw, Backend.invCube_sound x.sound⟩

@[inline] def sqrt (x : Model M f) (h : ∀ z, InCube z → 0 ≤ f z) :
    Model M (fun z => Real.sqrt (f z)) :=
  ⟨Backend.sqrt x.raw, Backend.sqrt_sound x.sound h⟩

@[inline] def bound (x : Model M f) := Backend.bound x.raw

theorem bound_mem (x : Model M f) {z : Point} (hz : InCube z) : x.bound.Mem (f z) :=
  Backend.bound_sound x.sound hz

/-- Fixed-point constants in the geometric evaluator all fit strictly inside the bias. -/
def code (n : Int) : Nat := (n * (SCALE : Int) + (BIAS : Int)).toNat

theorem toReal_code (n : Int) (h : -16384 ≤ n) : toReal (code n) = (n : ℝ) := by
  have hpos : 0 ≤ n * (SCALE : Int) + (BIAS : Int) := by
    norm_num [SCALE, BIAS] at *
    omega
  unfold toReal code
  have hc : (((n * (SCALE : Int) + (BIAS : Int)).toNat : Nat) : ℝ) =
      (n : ℝ) * (SCALE : ℝ) + (BIAS : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hpos
  rw [hc]
  norm_num [SCALE, BIAS]
  ring

@[inline] def integer (n : Int) (h : -16384 ≤ n := by decide) : Model M (fun _ => (n : ℝ)) :=
  number (code n) n (toReal_code n h)

@[inline] def times (x : Model M f) (n : Int) (h : -16384 ≤ n := by decide) :
    Model M (fun z => (n : ℝ) * f z) :=
  x.scale (code n) n (toReal_code n h)

end Model
end Protect4.Bulk
