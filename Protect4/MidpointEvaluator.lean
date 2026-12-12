import Protect4.BulkModel
import Protect4.MidpointAssembly

/-! A proof-carrying Taylor evaluator for the longest-edge parametrization.
Multiplying by the small weights before the second factor of each square
keeps the terms within the fixed-point range. -/

namespace Protect4.Midpoint
open Bulk TM5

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
    (hx : (n : ℝ) / 2^50 ≤ x ∧ x ≤ ((n : ℝ)+1) / 2^50)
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

def V.phi (p : V M a) (q : V M b) (r : V M c) (l : V M d) :
    Model M (fun z => phi4 (a z) (b z) (c z) (d z)) :=
  let k1 : Model M (fun _ => w1/3) := anchor 1390875 _ (by convert w1_div3_enclosure_50 using 1; norm_num)
  let k2 : Model M (fun _ => w2/3) := anchor 156500 _ (by convert w2_div3_enclosure_50 using 1; norm_num)
  let k3 : Model M (fun _ => w3/3) := anchor 87164 _ (by convert w3_div3_enclosure_50 using 1; norm_num)
  let k4 : Model M (fun _ => w4/3) := anchor 2430484 _ (by convert w4_div3_enclosure_50 using 1; norm_num)
  let k5 : Model M (fun _ => w5/3) := anchor 701810 _ (by convert w5_div3_enclosure_50 using 1; norm_num)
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
  anchor 8663973832345 octConst15 (by convert octConst15_enclosure_50 using 1; norm_num) -ₘ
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
end Protect4.Midpoint
