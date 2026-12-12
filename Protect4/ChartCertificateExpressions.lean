import Protect4.ChartCertificateObjective

/-! One straight-line evaluation of the two local objectives. The operations
are parameters so that the same expressions can be evaluated on real numbers
or on certified Taylor models. -/

namespace Protect4.ChartCertificate

inductive Anchor where
  | weight1 | weight2 | weight3 | weight4 | weight5 | invRoot | oct
  | area0 | area1 | area2 | area3

noncomputable def Anchor.val : Anchor → ℝ
  | .weight1 => w1 / 3
  | .weight2 => w2 / 3
  | .weight3 => w3 / 3
  | .weight4 => w4 / 3
  | .weight5 => w5 / 3
  | .invRoot => 1 / Real.sqrt 3
  | .oct => octConst15
  | .area0 => areaC0
  | .area1 => areaC1
  | .area2 => areaC2
  | .area3 => areaC3

structure Ops (α : Type) where
  coord : Fin 5 → α
  add : α → α → α
  sub : α → α → α
  neg : α → α
  mul : α → α → α
  sq : α → α
  scaleNat : Nat → α → α
  scaleInt : Int → α → α
  constInt : Int → α
  constRat : Int → Nat → α
  scaleRat : Int → Nat → α → α
  anchor : Anchor → α
  scaleAnchor : Anchor → α → α
  invOneAdd : α → α
  invNatAdd : Nat → α → α

structure Geometry (α : Type) where
  phi : α
  f1 : α
  f2 : α
  f3 : α
  f4 : α
  det : α

variable {α : Type}


def pairOdd (A : Ops α) (Tc Td : α) : α :=
  A.sub (A.scaleNat 4 (A.sq (A.add Tc Td))) (A.scaleNat 2 (A.sq (A.sub Tc Td)))

def pairOddExpanded (A : Ops α) (Tc Td : α) : α :=
  A.add (A.scaleNat 2 (A.add (A.sq Tc) (A.sq Td))) (A.scaleNat 12 (A.mul Tc Td))

def pairSym (A : Ops α) (E Tc Td : α) : α :=
  A.sub (A.sq (A.add E (A.scaleNat 2 (A.add Tc Td)))) (A.scaleNat 2 (A.sq (A.sub Tc Td)))

def pairSymExpanded (A : Ops α) (E Tc Td : α) : α :=
  A.add (A.add (A.add (A.sq E) (A.scaleNat 4 (A.mul E (A.add Tc Td)))) (A.scaleNat 2 (A.add (A.sq Tc) (A.sq Td))))
    (A.scaleNat 12 (A.mul Tc Td))

def pickPairOdd (A : Ops α) (useDir : Bool) (Tc Td : α) : α :=
  if useDir then pairOddExpanded A Tc Td else pairOdd A Tc Td

def pickPairSym (A : Ops α) (useDir : Bool) (E Tc Td : α) : α :=
  if useDir then pairSymExpanded A E Tc Td else pairSym A E Tc Td

def oddHorner (A : Ops α) (v0 v1 v2 v3 v4 v5 : Int)
    (tij tij2 s1 pr : α) : α :=
  let p0 := A.add (A.add (A.constInt v0) (A.scaleInt v1 tij)) (A.scaleInt v5 tij2)
  A.add (A.add (A.add p0 (A.scaleInt v2 s1)) (A.scaleInt v3 pr)) (A.mul tij (A.scaleInt v4 s1))

def edge4 (A : Ops α) (t t2 t3 : α) : α :=
  A.add (A.add (A.add (A.constInt (-1056)) (A.scaleInt (-56) t)) (A.scaleInt 921 t2)) (A.scaleInt (-79) t3)

def edge5 (A : Ops α) (t t2 t3 : α) : α :=
  A.add (A.add (A.add (A.constInt (-36)) (A.scaleInt (-12) t)) (A.scaleInt (-12) t2)) (A.scaleInt (-36) t3)

def third4 (A : Ops α) (tij tij2 s1 s2 s3 pr s1pr pr2 D2 s1D2 : α) : α :=
  let c0 := A.add (A.add (A.add (A.add (A.add (A.scaleInt 136 s2) (A.scaleInt 108 s3)) (A.scaleInt (-69) s1pr))
      (A.scaleInt 500 D2)) (A.scaleInt (-206) pr2)) (A.scaleInt 179 s1D2)
  let c1 := A.add (A.add (A.add (A.add (A.scaleInt 11 s1) (A.scaleInt (-30) s2)) (A.scaleInt 181 pr))
      (A.scaleInt 38 D2)) (A.scaleInt 24 s3)
  let c2 := A.add (A.scaleInt (-133) s2) (A.scaleInt 120 pr)
  A.add (A.add c0 (A.mul tij c1)) (A.mul tij2 c2)

def third5 (A : Ops α) (tij tij2 s1 s2 s3 pr s1pr pr2 D2 s1D2 : α) : α :=
  let c0 := A.add (A.sub (A.add (A.add (A.add (A.scaleInt 45 s2) (A.scaleInt 39 s3)) (A.scaleInt 27 s1pr))
      (A.scaleInt 12 D2)) pr2) (A.scaleInt 108 s1D2)
  let c1 := A.add (A.add (A.add (A.add (A.scaleInt (-81) s1) (A.scaleInt 277 s2)) (A.scaleInt 188 pr))
      (A.scaleInt (-497) D2)) (A.scaleInt (-110) s3)
  let c2 := A.add (A.scaleInt (-149) s2) (A.scaleInt (-500) pr)
  A.add (A.add c0 (A.mul tij c1)) (A.mul tij2 c2)

def pairHorner (A : Ops α) (d1 d2 d3 d4 d5 : Bool)
    (tij tij2 tij3 : α)
    (tac tac2 tac3 tbc tbc2 tbc3 Dc D2c : α)
    (tad tad2 tad3 tbd tbd2 tbd3 Dd D2d : α) :
    α × α × α × α × α :=
  let s1c := A.add tac tbc
  let s2c := A.add tac2 tbc2
  let s3c := A.add tac3 tbc3
  let prc := A.mul tac tbc
  let s1prc := A.mul s1c prc
  let pr2c := A.sq prc
  let s1D2c := A.mul s1c D2c
  let s1d := A.add tad tbd
  let s2d := A.add tad2 tbd2
  let s3d := A.add tad3 tbd3
  let prd := A.mul tad tbd
  let s1prd := A.mul s1d prd
  let pr2d := A.sq prd
  let s1D2d := A.mul s1d D2d
  let p1 := pickPairOdd A d1
    (A.mul (oddHorner A 205 168 (-270) (-500) 457 47 tij tij2 s1c prc) Dc)
    (A.mul (oddHorner A 205 168 (-270) (-500) 457 47 tij tij2 s1d prd) Dd)
  let p2 := pickPairOdd A d2
    (A.mul (oddHorner A 49 21 (-295) 500 334 88 tij tij2 s1c prc) Dc)
    (A.mul (oddHorner A 49 21 (-295) 500 334 88 tij tij2 s1d prd) Dd)
  let p3 := pickPairOdd A d3
    (A.mul (oddHorner A 111 500 (-167) 32 (-333) 342 tij tij2 s1c prc) Dc)
    (A.mul (oddHorner A 111 500 (-167) 32 (-333) 342 tij tij2 s1d prd) Dd)
  let E4 := edge4 A tij tij2 tij3
  let p4 := pickPairSym A d4 E4
    (third4 A tij tij2 s1c s2c s3c prc s1prc pr2c D2c s1D2c)
    (third4 A tij tij2 s1d s2d s3d prd s1prd pr2d D2d s1D2d)
  let E5 := edge5 A tij tij2 tij3
  let p5 := pickPairSym A d5 E5
    (third5 A tij tij2 s1c s2c s3c prc s1prc pr2c D2c s1D2c)
    (third5 A tij tij2 s1d s2d s3d prd s1prd pr2d D2d s1D2d)
  (p1, p2, p3, p4, p5)

/-- The eight chart coordinates left after fixing the zeroth vertex and
the second vertex's y coordinate. -/
structure Coordinates (α : Type) where
  x1 : α
  y1 : α
  z1 : α
  x2 : α
  z2 : α
  x3 : α
  y3 : α
  z3 : α

/-- Six pairwise dot products and four oriented triple determinants. -/
structure Invariants (α : Type) where
  g01 : α
  g02 : α
  g03 : α
  g12 : α
  g13 : α
  g23 : α
  d012 : α
  d013 : α
  d023 : α
  d123 : α

def coordinates (A : Ops α) (isT0 : Bool) :
    Coordinates α :=
  let u1 := A.coord 0
  let v1 := A.coord 1
  let t2 := A.coord 2
  let d3 := A.coord 3
  let v3 := A.coord 4
  let one := A.constInt 1
  let u3 := if isT0 then A.add (A.constInt (-1)) d3 else d3
  let inv_d1 := A.invOneAdd (A.add (A.sq u1) (A.sq v1))
  let inv_d2 := A.invOneAdd (A.sq t2)
  let inv_d3 := if isT0 then
      A.invNatAdd 2 (A.add (A.add (A.scaleInt (-2) d3) (A.sq d3)) (A.sq v3))
    else
      A.invOneAdd (A.add (A.sq d3) (A.sq v3))
  let x1 := A.mul (A.scaleNat 2 u1) inv_d1
  let y1 := A.mul (A.scaleNat 2 v1) inv_d1
  let z1 := A.sub one (A.scaleNat 2 inv_d1)
  let x2 := A.sub (A.scaleNat 2 inv_d2) one
  let z2 := A.mul (A.scaleNat 2 t2) inv_d2
  let x3 := A.mul (A.scaleNat 2 u3) inv_d3
  let y3 := A.sub (A.scaleNat 2 inv_d3) one
  let z3 := A.mul (A.scaleNat 2 v3) inv_d3
  ⟨x1, y1, z1, x2, z2, x3, y3, z3⟩

def invariants (A : Ops α) (c : Coordinates α) : Invariants α :=
  let x1 := c.x1
  let y1 := c.y1
  let z1 := c.z1
  let x2 := c.x2
  let z2 := c.z2
  let x3 := c.x3
  let y3 := c.y3
  let z3 := c.z3
  -- Sparse dot products
  let g01 := z1
  let g02 := z2
  let g03 := z3
  let g12 := A.add (A.mul x1 x2) (A.mul z1 z2)
  let g13 := A.add (A.add (A.mul x1 x3) (A.mul y1 y3)) (A.mul z1 z3)
  let g23 := A.add (A.mul x2 x3) (A.mul z2 z3)
  -- Sparse triple determinants
  let d012 := A.mul (A.neg y1) x2
  let d013 := A.sub (A.mul x1 y3) (A.mul y1 x3)
  let d023 := A.mul x2 y3
  let d123 := A.sub (A.mul x2 (A.sub (A.mul z1 y3) (A.mul y1 z3))) (A.mul z2 d013)
  ⟨g01, g02, g03, g12, g13, g23, d012, d013, d023, d123⟩

def separator (A : Ops α) (v : Invariants α) : α :=
  let g01 := v.g01
  let g02 := v.g02
  let g03 := v.g03
  let g12 := v.g12
  let g13 := v.g13
  let g23 := v.g23
  let d012 := v.d012
  let d013 := v.d013
  let d023 := v.d023
  let d123 := v.d123
  let g2_01 := A.sq g01; let g2_02 := A.sq g02; let g2_03 := A.sq g03
  let g2_12 := A.sq g12; let g2_13 := A.sq g13; let g2_23 := A.sq g23
  let g3_01 := A.mul g2_01 g01; let g3_02 := A.mul g2_02 g02; let g3_03 := A.mul g2_03 g03
  let g3_12 := A.mul g2_12 g12; let g3_13 := A.mul g2_13 g13; let g3_23 := A.mul g2_23 g23
  let d2_012 := A.sq d012; let d2_013 := A.sq d013; let d2_023 := A.sq d023; let d2_123 := A.sq d123
  -- Phi via Horner (optimal dir vs 2sq choices per pair!)
  let q01 := pairHorner A true true true true true g01 g2_01 g3_01
    g02 g2_02 g3_02 g12 g2_12 g3_12 d012 d2_012
    g03 g2_03 g3_03 g13 g2_13 g3_13 d013 d2_013
  let q02 := pairHorner A true true true false true g02 g2_02 g3_02
    g01 g2_01 g3_01 g12 g2_12 g3_12 (A.neg d012) d2_012
    g03 g2_03 g3_03 g23 g2_23 g3_23 d023 d2_023
  let q03 := pairHorner A true true true false true g03 g2_03 g3_03
    g01 g2_01 g3_01 g13 g2_13 g3_13 (A.neg d013) d2_013
    g02 g2_02 g3_02 g23 g2_23 g3_23 (A.neg d023) d2_023
  let q12 := pairHorner A true true true true true g12 g2_12 g3_12
    g01 g2_01 g3_01 g02 g2_02 g3_02 d012 d2_012
    g13 g2_13 g3_13 g23 g2_23 g3_23 d123 d2_123
  let q13 := pairHorner A true true true false false g13 g2_13 g3_13
    g01 g2_01 g3_01 g03 g2_03 g3_03 d013 d2_013
    g12 g2_12 g3_12 g23 g2_23 g3_23 (A.neg d123) d2_123
  let q23 := pairHorner A true true false true true g23 g2_23 g3_23
    g02 g2_02 g3_02 g03 g2_03 g3_03 d023 d2_023
    g12 g2_12 g3_12 g13 g2_13 g3_13 d123 d2_123
  let s1 := A.add (A.add (A.add (A.add (A.add q01.1 q02.1) q03.1) q12.1) q13.1) q23.1
  let s2 := A.add (A.add (A.add (A.add (A.add q01.2.1 q02.2.1) q03.2.1) q12.2.1) q13.2.1) q23.2.1
  let s3 := A.add (A.add (A.add (A.add (A.add q01.2.2.1 q02.2.2.1) q03.2.2.1) q12.2.2.1) q13.2.2.1) q23.2.2.1
  let s4 := A.add (A.add (A.add (A.add (A.add q01.2.2.2.1 q02.2.2.2.1) q03.2.2.2.1) q12.2.2.2.1) q13.2.2.2.1) q23.2.2.2.1
  let s5 := A.add (A.add (A.add (A.add (A.add q01.2.2.2.2 q02.2.2.2.2) q03.2.2.2.2) q12.2.2.2.2) q13.2.2.2.2) q23.2.2.2.2
  let hsum := A.add (A.add (A.add (A.add
      (A.scaleAnchor .weight1 s1)
      (A.scaleAnchor .weight2 s2))
      (A.scaleAnchor .weight3 s3))
      (A.scaleAnchor .weight4 s4))
      (A.scaleAnchor .weight5 s5)
  A.sub (A.anchor .oct) hsum

def geometry (A : Ops α) (isT0 : Bool) : Geometry α :=
  let c := coordinates A isT0
  let v := invariants A c
  let x1 := c.x1
  let y1 := c.y1
  let z1 := c.z1
  let x2 := c.x2
  let z2 := c.z2
  let x3 := c.x3
  let y3 := c.y3
  let z3 := c.z3
  let g01 := v.g01
  let g02 := v.g02
  let g03 := v.g03
  let g12 := v.g12
  let g13 := v.g13
  let g23 := v.g23
  let d012 := v.d012
  let d013 := v.d013
  let d023 := v.d023
  let d123 := v.d123
  let one := A.constInt 1
  let d2_012 := A.sq d012; let d2_013 := A.sq d013; let d2_023 := A.sq d023; let d2_123 := A.sq d123
  -- The cross-product formula gives a tighter remainder on the fourth face.
  let om01 := A.sub one g01; let om02 := A.sub one g02; let om03 := A.sub one g03
  let om12 := A.sub one g12; let om13 := A.sub one g13; let om23 := A.sub one g23
  let F1 := A.add (A.scaleNat 2 (A.mul (A.mul om01 om02) om12)) d2_012
  let F2 := A.add (A.scaleNat 2 (A.mul (A.mul om01 om03) om13)) d2_013
  let F3 := A.add (A.scaleNat 2 (A.mul (A.mul om02 om03) om23)) d2_023
  let bcx := A.sub x2 x1; let bcy := A.neg y1; let bcz := A.sub z2 z1
  let bdx := A.sub x3 x1; let bdy := A.sub y3 y1; let bdz := A.sub z3 z1
  let c4x := A.sub (A.mul bcy bdz) (A.mul bcz bdy)
  let c4y := A.sub (A.mul bcz bdx) (A.mul bcx bdz)
  let c4z := A.sub (A.mul bcx bdy) (A.mul bcy bdx)
  let F4_cross := A.add (A.add (A.sq c4x) (A.sq c4y)) (A.sq c4z)
  let D := A.sub (A.add (A.sub d123 d023) d013) d012
  ⟨separator A v, F1, F2, F3, F4_cross, D⟩

def p4Half (A : Ops α) (t : α) : α :=
  let u := A.sub t (A.constInt 4)
  let h3 := A.sub (A.constRat 1 512) (A.scaleRat 1 2048 u)
  let h2 := A.add (A.constRat (-1) 64) (A.mul u h3)
  let h1 := A.add (A.constRat 1 4) (A.mul u h2)
  A.add (A.constInt 2) (A.mul u h1)

def p3 (A : Ops α) (t : α) : α :=
  let u := A.sub t (A.constInt 3)
  let h3 := A.sub (A.constRat 1 144) (A.scaleRat 1 432 u)
  let h2 := A.add (A.constRat (-1) 24) (A.mul u h3)
  let h1 := A.add (A.constRat 1 2) (A.mul u h2)
  A.add (A.constInt 3) (A.mul u h1)

def areaPolynomial (A : Ops α) (t : α) : α :=
  let c0 := A.anchor .area0
  let c1 := A.anchor .area1
  let c2 := A.anchor .area2
  let c3 := A.anchor .area3
  A.mul t (A.add c0 (A.mul t (A.add c1 (A.mul t (A.add c2 (A.mul t c3))))))


def localArea (A : Ops α) (atT0 : Bool) (g : Geometry α) : α :=
  if atT0 then
    A.add (A.add (A.add (areaPolynomial A g.f1) (areaPolynomial A g.f2))
      (areaPolynomial A g.f3)) (areaPolynomial A g.f4)
  else
    A.add (A.add (p4Half A g.f1) (p4Half A g.f2))
      (A.scaleAnchor .invRoot (A.add (p3 A g.f3) (p3 A g.f4)))

def objective (A : Ops α) (atT0 : Bool) : α :=
  let g := geometry A atT0
  let area := localArea A atT0 g
  A.sub (A.mul (A.mul (A.mul g.phi area) area) area) (A.sq g.det)

end Protect4.ChartCertificate
