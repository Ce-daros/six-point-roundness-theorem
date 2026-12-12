import Protect4.WideReplay

/-! Executable form of the midpoint checker. Each tag agrees definitionally
with the proof-carrying evaluator. -/
def Protect4.Wide.TM2_5.times (x : Protect4.Wide.TM2_5) (n : Int) :=
  x.scale (Protect4.WideBulk.Model.code n)

namespace Protect4.Midpoint.High.Fast
open Wide
set_option maxRecDepth 50000
set_option maxHeartbeats 0
abbrev T := TM2_5
local infixl:65 " +ₘ " => TM2_5.add
local infixl:65 " -ₘ " => TM2_5.sub
local infixl:70 " *ₘ " => TM2_5.mul
def integer (i : Int) := TM2_5.const (WideBulk.Model.code i)
def zero := TM2_5.const ZERO
def one := TM2_5.const ONE
def anchor (n : Nat) := TM2_5.fromIv ⟨BIAS+n,BIAS+n+1,true⟩

structure V where
  x : T
  y : T
  z : T

def V.sub (p q : V) : V := ⟨p.x -ₘ q.x, p.y -ₘ q.y, p.z -ₘ q.z⟩
def V.dot (p q : V) := p.x *ₘ q.x +ₘ p.y *ₘ q.y +ₘ p.z *ₘ q.z
def V.cross (p q : V) : V :=
  ⟨p.y *ₘ q.z -ₘ p.z *ₘ q.y, p.z *ₘ q.x -ₘ p.x *ₘ q.z, p.x *ₘ q.y -ₘ p.y *ₘ q.x⟩
def V.det (p q r : V) := p.dot (q.cross r)
def V.face (ranged : Bool) (p q r : V) :=
  let v := (q.sub p).cross (r.sub p)
  let f := v.x.sq +ₘ v.y.sq +ₘ v.z.sq
  if ranged then TM2_5.fromIv f.bound.sqrt else f.sqrtExact
def V.area (p q r l : V) (b : Bool) :=
  p.face b q r +ₘ p.face b q l +ₘ p.face b r l +ₘ q.face b r l

def cosM (x : T) :=
  ((one -ₘ x.sq) *ₘ (one +ₘ x.sq).inv)

def sinM (x : T) :=
  ((x.times 2) *ₘ (one +ₘ x.sq).inv)

def horiz (x u v : T) :=
  ((x.times 2) *ₘ (one +ₘ u.sq +ₘ v.sq).inv)

def vertical (u v : T) :=
  ((one -ₘ u.sq -ₘ v.sq) *ₘ (one +ₘ u.sq +ₘ v.sq).inv)

def cube (x : T) :=
  (x.sq *ₘ x)

def g1 (t x y : T) :=
  (integer 205 +ₘ t.times 168 -ₘ (x +ₘ y).times 270 -ₘ (x *ₘ y).times 500
    +ₘ (t *ₘ (x +ₘ y)).times 457 +ₘ t.sq.times 47)

def g2 (t x y : T) :=
  (integer 49 +ₘ t.times 21 -ₘ (x +ₘ y).times 295 +ₘ (x *ₘ y).times 500
    +ₘ (t *ₘ (x +ₘ y)).times 334 +ₘ t.sq.times 88)

def g3 (t x y : T) :=
  (integer 111 +ₘ t.times 500 -ₘ (x +ₘ y).times 167 +ₘ (x *ₘ y).times 32
    -ₘ (t *ₘ (x +ₘ y)).times 333 +ₘ t.sq.times 342)

def e4 (t : T) :=
  (integer (-1056) -ₘ t.times 56 +ₘ t.sq.times 921 -ₘ (cube t).times 79)

def e5 (t : T) :=
  (integer (-36) -ₘ t.times 12 -ₘ t.sq.times 12 -ₘ (cube t).times 36)

def sym4 (t x y D : T) :=
  let s := x +ₘ y
  let q := x.sq +ₘ y.sq
  let r := cube x +ₘ cube y
  (q.times 136 +ₘ (t *ₘ s).times 11 +ₘ r.times 108 -ₘ (t *ₘ q).times 30
    -ₘ (x.sq *ₘ y +ₘ x *ₘ y.sq).times 69 +ₘ (t *ₘ x *ₘ y).times 181
    +ₘ D.times 500 -ₘ (x.sq *ₘ y.sq).times 206 +ₘ (s *ₘ D).times 179
    +ₘ (t *ₘ D).times 38 +ₘ (t *ₘ r).times 24 -ₘ (t.sq *ₘ q).times 133
    +ₘ (t.sq *ₘ (x *ₘ y)).times 120)

def sym5 (t x y D : T) :=
  let s := x +ₘ y
  let q := x.sq +ₘ y.sq
  let r := cube x +ₘ cube y
  (q.times 45 -ₘ (t *ₘ s).times 81 +ₘ r.times 39 +ₘ (t *ₘ q).times 277
    +ₘ (x.sq *ₘ y +ₘ x *ₘ y.sq).times 27 +ₘ (t *ₘ x *ₘ y).times 188
    +ₘ D.times 12 -ₘ (x.sq *ₘ y.sq) +ₘ (s *ₘ D).times 108
    -ₘ (t *ₘ D).times 497 -ₘ (t *ₘ r).times 110 -ₘ (t.sq *ₘ q).times 149
    -ₘ (t.sq *ₘ (x *ₘ y)).times 500)

def weighted (k e x y : T) :=
  let p := e +ₘ (x +ₘ y).times 2
  let q := x -ₘ y
  (k *ₘ p *ₘ p -ₘ (k *ₘ q *ₘ q).times 2)

def quad (k : T) (edge : V → V → T) (third : V → V → V → T) (p q r l : V) :=
  (weighted k (edge p q) (third p q r) (third p q l) +ₘ
   weighted k (edge p r) (third p r q) (third p r l) +ₘ
   weighted k (edge p l) (third p l q) (third p l r) +ₘ
   weighted k (edge q r) (third q r p) (third q r l) +ₘ
   weighted k (edge q l) (third q l p) (third q l r) +ₘ
   weighted k (edge r l) (third r l p) (third r l q))
def odd (k : T) := quad k (fun _ _ => zero)

def V.phi (p q r l : V) :=
  let k1 := anchor 1493441156813115
  let k2 := anchor 168040688926433
  let k3 := anchor 93592358577252
  let k4 := anchor 2609713055331931
  let k5 := anchor 753563760893118
  let H1 := odd k1
    (fun i j k => g1 (i.dot j) (i.dot k) (j.dot k) *ₘ i.det j k) p q r l
  let H2 := odd k2
    (fun i j k => g2 (i.dot j) (i.dot k) (j.dot k) *ₘ i.det j k) p q r l
  let H3 := odd k3
    (fun i j k => g3 (i.dot j) (i.dot k) (j.dot k) *ₘ i.det j k) p q r l
  let H4 := quad k4 (fun i j => e4 (i.dot j))
    (fun i j k => sym4 (i.dot j) (i.dot k) (j.dot k) (i.det j k).sq) p q r l
  let H5 := quad k5 (fun i j => e5 (i.dot j))
    (fun i j k => sym5 (i.dot j) (i.dot k) (j.dot k) (i.det j k).sq) p q r l
  anchor 9302871065831380583853 -ₘ (H1 +ₘ H2 +ₘ H3 +ₘ H4 +ₘ H5)

private def localBox (square : Bool) : Box5 :=
  let r := SCALE / 65536
  let a := ZERO - r
  let b := ZERO + r
  let c := if square then ONE else ZERO
  ⟨a,b,a,b,a,b,a,b,c-r,c+r⟩

private def inside (A B : Box5) : Bool :=
  (List.finRange 5).all fun i => (A.lo i).ble (B.lo i) && (B.hi i).ble (A.hi i)

def run (tag : Nat) (B : Box5) : Bool :=
  let u := B.coordTM2 0
  let v := B.coordTM2 1
  let t := B.coordTM2 2
  let s := B.coordTM2 3
  let w := B.coordTM2 4
  let x := horiz u u v
  let y := horiz v u v
  let k := vertical u v
  let a : V := ⟨x,y,k⟩
  let b : V := ⟨x,y,k.neg⟩
  let c : V := ⟨cosM t,zero,sinM t⟩
  let d : V := ⟨(cosM s).neg *ₘ sinM w, cosM s *ₘ cosM w, sinM s⟩
  match tag with
  | 5 =>
    let N := a.area b c d false
    let D := (b.sub a).det (c.sub a) (d.sub a)
    (a.phi b c d *ₘ N *ₘ N *ₘ N -ₘ D.sq).bound.isPos
  | 6 =>
    let P := k.sq.times 432 *ₘ a.phi b c d
    let test := fun r => k.bound.isPos && (P -ₘ a.area b c d r).bound.isPos
    test true || test false
  | 7 => (one -ₘ k.sq.times 2).bound.isPos &&
    ((a.phi b c d).times 100 *ₘ (one -ₘ k.sq).sqrtExact -ₘ k).bound.isPos
  | 8 => (u.sq +ₘ v.sq -ₘ one).bound.isPos
  | 9 => (s -ₘ t).bound.isPos
  | 10 => (s.neg -ₘ t).bound.isPos
  | 11 => (a.dot b -ₘ b.dot c).bound.isPos
  | 12 => (a.dot b -ₘ a.dot d).bound.isPos
  | 13 => (a.dot b -ₘ b.dot d).bound.isPos
  | 14 => (a.dot b -ₘ c.dot d).bound.isPos
  | 15 => inside (localBox false) B
  | 16 => inside (localBox true) B
  | _ => false

attribute [local irreducible] TM2_5.mul TM2_5.add TM2_5.sub TM2_5.scale TM2_5.sq TM2_5.inv TM2_5.neg
  TM2_5.sqrtExact TM2_5.bound MIv.isPos TM2_5.fromIv TM2_5.const Box5.coordTM2
theorem correct (tag : Nat) (B : Box5) : run tag B = check tag B := by
  match tag with
  | 0 => exact Eq.refl _
  | 1 => exact Eq.refl _
  | 2 => exact Eq.refl _
  | 3 => exact Eq.refl _
  | 4 => exact Eq.refl _
  | 5 => exact Eq.refl _
  | 6 => exact Eq.refl _
  | 7 => exact Eq.refl _
  | 8 => exact Eq.refl _
  | 9 => exact Eq.refl _
  | 10 => exact Eq.refl _
  | 11 => exact Eq.refl _
  | 12 => exact Eq.refl _
  | 13 => exact Eq.refl _
  | 14 => exact Eq.refl _
  | 15 => exact Eq.refl _
  | 16 => exact Eq.refl _
  | _ + 17 => exact Eq.refl _

/-- Retry a rejected leaf by bisecting the widest side. Both children
must pass. An exhausted budget never accepts an unresolved box. -/
def longest (B : Box5) : Fin 5 :=
  let width := fun i => B.hi i - B.lo i
  (List.finRange 5).foldl (fun i j => if width i < width j then j else i) 0

def retry (tag : Nat) : Nat → Box5 → Bool
  | 0, B => run tag B
  | n+1, B =>
    run tag B ||
      (let halves := B.splitHalf (longest B)
       retry tag n halves.1 && retry tag n halves.2)

theorem retry_sound (tag n : Nat) (B : Box5) (h : retry tag n B = true) :
    ∀ z, B.Mem z → Covered z := by
  have leaf (A : Box5) (ok : run tag A = true) : ∀ z, A.Mem z → Covered z :=
    (evaluate TM2_5 tag A).sound ((correct tag A).symm.trans ok)
  induction n generalizing B with
  | zero => exact leaf B h
  | succ n ih =>
    rw [retry, Bool.or_eq_true] at h
    rcases h with ok | children
    · exact leaf B ok
    simp only [Bool.and_eq_true] at children
    obtain ⟨hl,hr⟩ := children
    intro z hz
    rcases B.mem_splitAt (longest B) _ hz with hz | hz
    · exact ih _ hl z hz
    · exact ih _ hr z hz

def verify (extra : Nat) := WideBulk.verify (fun tag => retry tag extra)

theorem covered {extra depth : Nat} {bytes : ByteArray} {B : Box5}
    (h : verify extra bytes depth B = true) : ∀ z, B.Mem z → Covered z :=
  WideBulk.verify_sound (fun tag => retry_sound tag extra) h

theorem conjecture_of_verified_shards (localBounds : ∀ b, RemainderBound b)
    (axes : List (Fin 5)) (certs : Nat → ByteArray) (depth extra : Nat)
    (h : ∀ i < 2^axes.length,
      verify extra (certs i) depth (WideBulk.shardBox axes root i) = true) :
    Protect4Conjecture := by
  apply conjecture_of_parts localBounds
  intro z hz
  obtain ⟨i,hi,hz'⟩ := WideBulk.exists_mem_shard axes hz
  exact covered (h i hi) z hz'

end Protect4.Midpoint.High.Fast
