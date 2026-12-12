import Protect4.Wide
import Protect4.MidpointLocal
import Protect4.PhiHorner

namespace Protect4.WideBulk
open Wide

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

@[inline] def integer (n : Int) (h : -16384 ≤ n := by decide) : Model M (fun _ => (n : ℝ)) :=
  number (code n) n (toReal_code n h)

@[inline] def times (x : Model M f) (n : Int) (h : -16384 ≤ n := by decide) :
    Model M (fun z => (n : ℝ) * f z) :=
  x.scale (code n) n (toReal_code n h)

end Model
end Protect4.WideBulk
namespace Protect4.WideBulk

open Wide

/-- The two starting boxes for the five chart coordinates, in the order
`u₁, v₁, t₂, u₃, v₃` used by the chart coverage theorem. -/
def rootBox (north : Bool) : Box5 :=
  let tMin := if north then ZERO else NEG_ONE
  ⟨NEG_ONE, ONE, NEG_ONE, ONE, tMin, ONE, NEG_ONE, ONE, tMin, ONE⟩

private lemma coord_bounds {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1) :
    (-1 ≤ x ∧ x ≤ 1) ∧ (-1 ≤ y ∧ y ≤ 1) := by
  constructor <;> constructor <;> nlinarith only [h, sq_nonneg x, sq_nonneg y]

theorem south_mem_root {u v t s w : ℝ} (h : InDomain5S u v t s w) :
    (rootBox false).Mem ![u, v, t, s, w] := by
  obtain ⟨huv, htlo, hthi, hsw, _⟩ := h
  obtain ⟨hu, hv⟩ := coord_bounds huv
  obtain ⟨hs, hw⟩ := coord_bounds hsw
  intro i
  fin_cases i <;>
    simpa [rootBox, Box5.lo, Box5.hi, toReal_neg_one, toReal_one] using
      (by first | exact hu | exact hv | exact And.intro htlo hthi | exact hs | exact hw)

theorem north_mem_root {u v t s w : ℝ} (h : InDomain5N u v t s w) :
    (rootBox true).Mem ![u, v, t, s, w] := by
  obtain ⟨huv, htlo, hthi, hsw, hwlo, _⟩ := h
  obtain ⟨hu, hv⟩ := coord_bounds huv
  obtain ⟨hs, hw⟩ := coord_bounds hsw
  intro i
  fin_cases i <;>
    simpa [rootBox, Box5.lo, Box5.hi, toReal_neg_one, toReal_one, toReal_zero] using
      (by first | exact hu | exact hv | exact And.intro htlo hthi | exact hs |
          exact And.intro hwlo hw.2)

/-- Independent job `i` after splitting all boxes along `axes`, left subtree first. -/
def shardBox : List (Fin 5) → Box5 → Nat → Box5
  | [], B, _ => B
  | ax :: axes, B, i =>
    let n := 2 ^ axes.length
    if i < n then shardBox axes (B.splitHalf ax).1 i
    else shardBox axes (B.splitHalf ax).2 (i - n)

theorem exists_mem_shard (axes : List (Fin 5)) {B : Box5} {x : Fin 5 → ℝ} (hx : B.Mem x) :
    ∃ i < 2 ^ axes.length, (shardBox axes B i).Mem x := by
  induction axes generalizing B with
  | nil => exact ⟨0, by decide, hx⟩
  | cons ax axes ih =>
    rcases B.mem_splitAt ax _ hx with hl | hr
    · obtain ⟨i, hi, hmem⟩ := ih (B := (B.splitHalf ax).1) hl
      refine ⟨i, ?_, ?_⟩
      · simp only [List.length_cons, pow_succ]
        omega
      · simpa [shardBox, hi] using hmem
    · obtain ⟨i, hi, hmem⟩ := ih (B := (B.splitHalf ax).2) hr
      refine ⟨i + 2 ^ axes.length, ?_, ?_⟩
      · simp only [List.length_cons, pow_succ]
        omega
      · simpa [shardBox, Nat.not_lt_of_ge (Nat.le_add_left _ _)] using hmem

/-- Parse a single preorder tree. Bytes 0 through 4 bisect the corresponding
coordinate. All other bytes are passed to `check` as leaf hints.
A successful parse returns the position immediately after the tree. -/
def replay (check : Nat → Box5 → Bool) (bytes : ByteArray) :
    Nat → Box5 → Nat → Option Nat
  | 0, _, _ => none
  | depth + 1, B, i => do
    let op := (← bytes[i]?).toNat
    if h : op < 5 then
      let (left, right) := B.splitHalf ⟨op, h⟩
      let next ← replay check bytes depth left (i + 1)
      replay check bytes depth right next
    else if check op B then some (i + 1) else none

theorem replay_sound {P : (Fin 5 → ℝ) → Prop} {check : Nat → Box5 → Bool}
    (leaf : ∀ tag B, check tag B = true → ∀ x, B.Mem x → P x)
    (bytes : ByteArray) (depth : Nat) {B : Box5} {i next : Nat}
    (h : replay check bytes depth B i = some next) :
    ∀ x, B.Mem x → P x := by
  induction depth generalizing B i next with
  | zero => simp [replay] at h
  | succ depth ih =>
    cases hread : bytes[i]? with
    | none => simp [replay, hread] at h
    | some byte =>
      by_cases hax : byte.toNat < 5
      · let ax : Fin 5 := ⟨byte.toNat, hax⟩
        cases hl : replay check bytes depth (B.splitHalf ax).1 (i + 1) with
        | none =>
            simp [replay, hread, hax, hl, ax] at h
        | some mid =>
            have hr : replay check bytes depth (B.splitHalf ax).2 mid = some next := by
              simpa [replay, hread, hax, ax, hl] using h
            intro x hx
            rcases B.mem_splitAt ax _ hx with hx | hx
            · exact ih hl x hx
            · exact ih hr x hx
      · by_cases hok : check byte.toNat B = true
        · exact leaf _ B hok
        · simp [replay, hread, hax, hok] at h

/-- Check one complete byte stream and reject trailing bytes. -/
def verify (check : Nat → Box5 → Bool) (bytes : ByteArray) (depth : Nat) (B : Box5) : Bool :=
  replay check bytes depth B 0 == some bytes.size

theorem verify_sound {P : (Fin 5 → ℝ) → Prop} {check : Nat → Box5 → Bool}
    (leaf : ∀ tag B, check tag B = true → ∀ x, B.Mem x → P x)
    {bytes : ByteArray} {depth : Nat} {B : Box5} (h : verify check bytes depth B = true) :
    ∀ x, B.Mem x → P x := replay_sound leaf bytes depth (beq_iff_eq.mp h)

end Protect4.WideBulk
namespace Protect4.Midpoint.High
open Wide
set_option maxHeartbeats 1500000
attribute [local irreducible] phi4 tetScore chart
def root : Box5 := ⟨NEG_ONE, ONE, NEG_ONE, ONE, ZERO, ONE, NEG_ONE, ONE, NEG_ONE, ONE⟩

theorem mem_root {u v t s w : ℝ} (h : Domain u v t s w) : root.Mem ![u,v,t,s,w] := by
  obtain ⟨hd,ht,hT,hs,hw,_⟩ := h
  have hS := abs_le.mp (hs.trans hT)
  obtain ⟨hw₁,hw₂⟩ := abs_le.mp hw
  intro i
  fin_cases i <;>
    simp [root, Box5.lo, Box5.hi, toReal_zero, toReal_one, toReal_neg_one] <;>
    constructor <;> nlinarith [sq_nonneg u, sq_nonneg v, hS.1, hS.2]

theorem four_point_of_cover (cover : ∀ z, root.Mem z → GoalAt z) : FourPointBound := by
  intro x hu
  obtain ⟨σ,u,v,t,s,w,hd,hg⟩ := exists_chart x hu
  let z : Point := ![u,v,t,s,w]
  have hv : Valid (points z) := by
    by_cases hc : center z
    · exact center_valid hc
    have hs := cover z (mem_root hd) hd hc
    exact ⟨hs.le, fun he => (hs.ne he).elim⟩
  have hp (i : Fin 4) : (points z i).normSq = 1 := chart_unit ..
  have hx (i : Fin 4) : (x (σ i)).normSq = 1 := hu _
  rw [← tetScore_perm x σ, ← phi4_perm x σ,
    tetScore_eq_of_dot_eq (x := fun i => x (σ i)) hx hp hg,
    phi4_eq_of_dot_eq (x := fun i => x (σ i)) hx hp hg]
  refine ⟨hv.1, fun he i j hij => ?_⟩
  have h := hg (σ.symm i) (σ.symm j)
  simp only [Equiv.apply_symm_apply] at h
  rw [h]
  exact hv.2 he _ _ (σ.symm.injective.ne hij)

end Protect4.Midpoint.High
namespace Protect4.Midpoint.High
open WideBulk Wide

set_option maxHeartbeats 450000
set_option maxRecDepth 8000

noncomputable section
namespace Eval
variable {M : Type} [Backend M]
abbrev Vec := Point → Vec3

structure V (M : Type) [Backend M] (p : Vec) where
  x : Model M (fun z => (p z).x)
  y : Model M (fun z => (p z).y)
  z : Model M (fun z => (p z).z)

variable {a b c d : Vec} {f g h j : Scalar}

local infixl:65 " +ₘ " => Model.add
local infixl:65 " -ₘ " => Model.sub
local infixl:70 " *ₘ " => Model.mul

def zero : Model M (fun _ => 0) := Model.number ZERO 0 toReal_zero
def one : Model M (fun _ => 1) := Model.number ONE 1 toReal_one

def V.sub (p : V M a) (q : V M b) : V M (fun z => a z - b z) :=
  ⟨p.x -ₘ q.x, p.y -ₘ q.y, p.z -ₘ q.z⟩

def V.dot (p : V M a) (q : V M b) : Model M (fun z => (a z).dot (b z)) :=
  p.x *ₘ q.x +ₘ p.y *ₘ q.y +ₘ p.z *ₘ q.z

def V.cross (p : V M a) (q : V M b) : V M (fun z => (a z).cross (b z)) :=
  ⟨p.y *ₘ q.z -ₘ p.z *ₘ q.y, p.z *ₘ q.x -ₘ p.x *ₘ q.z, p.x *ₘ q.y -ₘ p.y *ₘ q.x⟩

def V.det (p : V M a) (q : V M b) (r : V M c) :
    Model M (fun z => det3 (a z) (b z) (c z)) :=
  (p.dot (q.cross r)).cast (by intro z; dsimp [Vec3.dot, Vec3.cross, det3]; ring)

def V.face (p : V M a) (q : V M b) (r : V M c) :
    Model M (fun z => faceDoubleArea (a z) (b z) (c z)) :=
  let v := (q.sub p).cross (r.sub p)
  (v.x.sq +ₘ v.y.sq +ₘ v.z.sq).sqrt (by intros; positivity)

def V.area (p : V M a) (q : V M b) (r : V M c) (l : V M d) :
    Model M (fun z => tetDoubleArea (a z) (b z) (c z) (d z)) :=
  p.face q r +ₘ p.face q l +ₘ p.face r l +ₘ q.face r l

def V.volume (p : V M a) (q : V M b) (r : V M c) (l : V M d) :
    Model M (fun z => tetDet (a z) (b z) (c z) (d z)) :=
  (q.sub p).det (r.sub p) (l.sub p)

def cosM (x : Model M f) : Model M (fun z => cosHalf (f z)) :=
  ((one -ₘ x.sq) *ₘ (one +ₘ x.sq).inv).cast (by intro; rw [cosHalf,div_eq_mul_inv])

def sinM (x : Model M f) : Model M (fun z => sinHalf (f z)) :=
  ((x.times 2) *ₘ (one +ₘ x.sq).inv).cast (by intro; norm_num [sinHalf,div_eq_mul_inv])

def horiz (x : Model M f) (u : Model M g) (v : Model M h) :
    Model M (fun z => 2*f z/(1+g z^2+h z^2)) :=
  ((x.times 2) *ₘ (one +ₘ u.sq +ₘ v.sq).inv).cast (by intro; norm_num [div_eq_mul_inv])

def vertical (u : Model M f) (v : Model M g) : Model M (fun z => height (f z) (g z)) :=
  ((one -ₘ u.sq -ₘ v.sq) *ₘ (one +ₘ u.sq +ₘ v.sq).inv).cast
    (by intro; rw [height,div_eq_mul_inv])

def cube (x : Model M f) : Model M (fun z => f z ^ 3) :=
  (x.sq *ₘ x).cast (by intro; ring)

def g1 (t : Model M f) (x : Model M g) (y : Model M h) :
    Model M (fun z => gOdd1 (f z) (g z) (h z)) :=
  (Model.integer 205 +ₘ t.times 168 -ₘ (x +ₘ y).times 270 -ₘ (x *ₘ y).times 500
    +ₘ (t *ₘ (x +ₘ y)).times 457 +ₘ t.sq.times 47).cast (by intro; norm_num [gOdd1])

def g2 (t : Model M f) (x : Model M g) (y : Model M h) :
    Model M (fun z => gOdd2 (f z) (g z) (h z)) :=
  (Model.integer 49 +ₘ t.times 21 -ₘ (x +ₘ y).times 295 +ₘ (x *ₘ y).times 500
    +ₘ (t *ₘ (x +ₘ y)).times 334 +ₘ t.sq.times 88).cast (by intro; norm_num [gOdd2])

def g3 (t : Model M f) (x : Model M g) (y : Model M h) :
    Model M (fun z => gOdd3 (f z) (g z) (h z)) :=
  (Model.integer 111 +ₘ t.times 500 -ₘ (x +ₘ y).times 167 +ₘ (x *ₘ y).times 32
    -ₘ (t *ₘ (x +ₘ y)).times 333 +ₘ t.sq.times 342).cast (by intro; norm_num [gOdd3])

def e4 (t : Model M f) : Model M (fun z => fSym4 (f z)) :=
  (Model.integer (-1056) -ₘ t.times 56 +ₘ t.sq.times 921 -ₘ (cube t).times 79).cast
    (by intro; norm_num [fSym4])

def e5 (t : Model M f) : Model M (fun z => fSym5 (f z)) :=
  (Model.integer (-36) -ₘ t.times 12 -ₘ t.sq.times 12 -ₘ (cube t).times 36).cast
    (by intro; norm_num [fSym5])

def sym4 (t : Model M f) (x : Model M g) (y : Model M h) (D : Model M j) :
    Model M (fun z => hSym4 (f z) (g z) (h z) (j z)) :=
  let s := x +ₘ y
  let q := x.sq +ₘ y.sq
  let r := cube x +ₘ cube y
  (q.times 136 +ₘ (t *ₘ s).times 11 +ₘ r.times 108 -ₘ (t *ₘ q).times 30
    -ₘ (x.sq *ₘ y +ₘ x *ₘ y.sq).times 69 +ₘ (t *ₘ x *ₘ y).times 181
    +ₘ D.times 500 -ₘ (x.sq *ₘ y.sq).times 206 +ₘ (s *ₘ D).times 179
    +ₘ (t *ₘ D).times 38 +ₘ (t *ₘ r).times 24 -ₘ (t.sq *ₘ q).times 133
    +ₘ (t.sq *ₘ (x *ₘ y)).times 120).cast (by intro; norm_num [hSym4])

def sym5 (t : Model M f) (x : Model M g) (y : Model M h) (D : Model M j) :
    Model M (fun z => hSym5 (f z) (g z) (h z) (j z)) :=
  let s := x +ₘ y
  let q := x.sq +ₘ y.sq
  let r := cube x +ₘ cube y
  (q.times 45 -ₘ (t *ₘ s).times 81 +ₘ r.times 39 +ₘ (t *ₘ q).times 277
    +ₘ (x.sq *ₘ y +ₘ x *ₘ y.sq).times 27 +ₘ (t *ₘ x *ₘ y).times 188
    +ₘ D.times 12 -ₘ (x.sq *ₘ y.sq) +ₘ (s *ₘ D).times 108
    -ₘ (t *ₘ D).times 497 -ₘ (t *ₘ r).times 110 -ₘ (t.sq *ₘ q).times 149
    -ₘ (t.sq *ₘ (x *ₘ y)).times 500).cast (by intro; norm_num [hSym5])

private def anchor (n : Nat) (x : ℝ)
    (hx : (n : ℝ) / 2^80 ≤ x ∧ x ≤ ((n : ℝ)+1) / 2^80)
    (hl : inRange (BIAS+n) = true := by decide)
    (hh : inRange (BIAS+n+1) = true := by decide) : Model M (fun _ => x) :=
  Model.fromIv ⟨BIAS+n,BIAS+n+1,true⟩ x (by
    intro _
    refine ⟨hl,hh,?_,?_⟩
    · norm_num [toReal, SCALE, BIAS, add_comm] at hx ⊢
      exact hx.1
    · convert hx.2 using 1
      unfold toReal
      push_cast
      norm_num [SCALE]
      ring)

def weighted {w : ℝ} (k : Model M (fun _ => w/3)) (e : Model M f)
    (x : Model M g) (y : Model M h) :
    Model M (fun z => w * pairTerm (f z) (g z) (h z)) :=
  let p := e +ₘ (x +ₘ y).times 2
  let q := x -ₘ y
  (k *ₘ p *ₘ p -ₘ (k *ₘ q *ₘ q).times 2).cast
    (by intro z; norm_num [pairTerm]; ring)

abbrev Edge (M : Type) [Backend M] (E : Vec3 → Vec3 → ℝ) :=
  ∀ {p q : Vec}, V M p → V M q → Model M (fun z => E (p z) (q z))

abbrev Third (M : Type) [Backend M] (T : Vec3 → Vec3 → Vec3 → ℝ) :=
  ∀ {p q r : Vec}, V M p → V M q → V M r → Model M (fun z => T (p z) (q z) (r z))

def quad (w : ℝ) (E : Vec3 → Vec3 → ℝ) (T : Vec3 → Vec3 → Vec3 → ℝ)
    (k : Model M (fun _ => w/3)) (edge : Edge M E) (third : Third M T)
    (p : V M a) (q : V M b) (r : V M c) (l : V M d) :
    Model M (fun z => w * quadSum E T (a z) (b z) (c z) (d z)) :=
  (weighted k (edge p q) (third p q r) (third p q l) +ₘ
   weighted k (edge p r) (third p r q) (third p r l) +ₘ
   weighted k (edge p l) (third p l q) (third p l r) +ₘ
   weighted k (edge q r) (third q r p) (third q r l) +ₘ
   weighted k (edge q l) (third q l p) (third q l r) +ₘ
   weighted k (edge r l) (third r l p) (third r l q)).cast
     (by intro; simp only [quadSum, mul_add])

def odd (w : ℝ) (T : Vec3 → Vec3 → Vec3 → ℝ)
    (k : Model M (fun _ => w/3)) (third : Third M T)
    (p : V M a) (q : V M b) (r : V M c) (l : V M d) :
    Model M (fun z => w * quadSumOdd T (a z) (b z) (c z) (d z)) :=
  (quad w (fun _ _ => 0) T k (fun _ _ => zero) third p q r l).cast
    (by intro; rw [quadSum_zero_eq_quadSumOdd])

private theorem sqrt_bounds :
    (17320508075688772935274463415058723669428 : ℝ) / 10 ^ 40 ≤ Real.sqrt 3 ∧
    Real.sqrt 3 ≤ (17320508075688772935274463415058723669429 : ℝ) / 10 ^ 40 :=
  ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩⟩

def V.phi (p : V M a) (q : V M b) (r : V M c) (l : V M d) :
    Model M (fun z => phi4 (a z) (b z) (c z) (d z)) :=
  let k1 : Model M (fun _ => w1/3) := anchor 1493441156813115 _ (by
    unfold w1
    obtain ⟨hl,hu⟩ := sqrt_bounds
    constructor <;> linarith only [hl,hu])
  let k2 : Model M (fun _ => w2/3) := anchor 168040688926433 _ (by
    unfold w2; constructor <;> norm_num)
  let k3 : Model M (fun _ => w3/3) := anchor 93592358577252 _ (by
    unfold w3
    obtain ⟨hl,hu⟩ := sqrt_bounds
    constructor <;> linarith only [hl,hu])
  let k4 : Model M (fun _ => w4/3) := anchor 2609713055331931 _ (by
    unfold w4
    obtain ⟨hl,hu⟩ := sqrt_bounds
    constructor <;> linarith only [hl,hu])
  let k5 : Model M (fun _ => w5/3) := anchor 753563760893118 _ (by
    unfold w5; constructor <;> norm_num)
  let H1 := odd w1 T1Odd k1
    (fun i j k => g1 (i.dot j) (i.dot k) (j.dot k) *ₘ i.det j k) p q r l
  let H2 := odd w2 T2Odd k2
    (fun i j k => g2 (i.dot j) (i.dot k) (j.dot k) *ₘ i.det j k) p q r l
  let H3 := odd w3 T3Odd k3
    (fun i j k => g3 (i.dot j) (i.dot k) (j.dot k) *ₘ i.det j k) p q r l
  let H4 := quad w4 E4Sym T4Sym k4 (fun i j => e4 (i.dot j))
    (fun i j k => sym4 (i.dot j) (i.dot k) (j.dot k) (i.det j k).sq) p q r l
  let H5 := quad w5 E5Sym T5Sym k5 (fun i j => e5 (i.dot j))
    (fun i j k => sym5 (i.dot j) (i.dot k) (j.dot k) (i.det j k).sq) p q r l
  anchor 9302871065831380583853 octConst15 (by
    rw [octConst15_eq]
    obtain ⟨hl,hu⟩ := sqrt_bounds
    constructor <;> linarith only [hl,hu]) -ₘ
    (H1 +ₘ H2 +ₘ H3 +ₘ H4 +ₘ H5)

abbrev image (B : Box5) (i : Fin 4) (z : Point) := points (B.affineMap z) i

private def combine (P : Model M f) (N : Model M g) (D : Model M h) :
    Model M (fun z => f z * g z ^ 3 - h z ^ 2) :=
  (P *ₘ N *ₘ N *ₘ N -ₘ D.sq).cast (by intro; ring)

def residualModel (M : Type) [Backend M] (B : Box5) :
    Model M (fun z => residual (B.affineMap z)) :=
  let u := Model.coord M B 0
  let v := Model.coord M B 1
  let t := Model.coord M B 2
  let s := Model.coord M B 3
  let w := Model.coord M B 4
  let x := horiz u u v
  let y := horiz v u v
  let k := vertical u v
  let p : V M (image B 0) := ⟨x,y,k⟩
  let q : V M (image B 1) := ⟨x,y,k.neg⟩
  let r : V M (image B 2) := ⟨cosM t,zero,sinM t⟩
  let l : V M (image B 3) := ⟨(cosM s).neg *ₘ sinM w, cosM s *ₘ cosM w, sinM s⟩
  let N := p.area q r l
  let P := p.phi q r l
  combine P N (p.volume q r l)

def positive (M : Type) [Backend M] (B : Box5) : Bool :=
  (residualModel M B).bound.isPos

attribute [local irreducible] residual residualModel

theorem positive_sound {M : Type} [Backend M] {B : Box5} (h : positive M B = true)
    (x : Point) (hx : B.Mem x) : 0 < residual x := by
  obtain ⟨z,hz,he⟩ := B.exists_affine_preimage hx
  have hpos := MIv.isPos_sound (I := (residualModel M B).bound)
    (x := residual (B.affineMap z)) ((residualModel M B).bound_mem hz) h
  rw [he] at hpos
  exact hpos

end Eval
end
end Protect4.Midpoint.High
namespace Protect4.Midpoint.High
open WideBulk Wide Eval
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
    (h : WideBulk.verify check bytes depth B = true) : ∀ z, B.Mem z → Covered z :=
  WideBulk.verify_sound (fun tag box => (evaluate TM2_5 tag box).sound) h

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
      WideBulk.verify check (certs i) depth (WideBulk.shardBox axes root i) = true) :
    Protect4Conjecture := by
  apply conjecture_of_parts localBounds
  intro z hz
  obtain ⟨i,hi,hz'⟩ := WideBulk.exists_mem_shard axes hz
  exact covered_of_verify (h i hi) z hz'

end
end Protect4.Midpoint.High
