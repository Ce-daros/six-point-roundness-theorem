import Protect4.ChartCertificateExpressions

/-! The local straight-line program commutes with maps preserving its scalar operations. -/

namespace Protect4.ChartCertificate

variable {α β : Type}

structure Ops.Hom (A : Ops α) (B : Ops β) (m : α → β) : Prop where
  coord : ∀ i, m (A.coord i) = B.coord i
  add : ∀ s t, m (A.add s t) = B.add (m s) (m t)
  sub : ∀ s t, m (A.sub s t) = B.sub (m s) (m t)
  neg : ∀ s, m (A.neg s) = B.neg (m s)
  mul : ∀ s t, m (A.mul s t) = B.mul (m s) (m t)
  sq : ∀ s, m (A.sq s) = B.sq (m s)
  scaleNat : ∀ k t, m (A.scaleNat k t) = B.scaleNat k (m t)
  scaleInt : ∀ k t, m (A.scaleInt k t) = B.scaleInt k (m t)
  constInt : ∀ k, m (A.constInt k) = B.constInt k
  constRat : ∀ p q, m (A.constRat p q) = B.constRat p q
  scaleRat : ∀ p q t, m (A.scaleRat p q t) = B.scaleRat p q (m t)
  anchor : ∀ a, m (A.anchor a) = B.anchor a
  scaleAnchor : ∀ a t, m (A.scaleAnchor a t) = B.scaleAnchor a (m t)
  invOneAdd : ∀ t, m (A.invOneAdd t) = B.invOneAdd (m t)
  invNatAdd : ∀ k t, m (A.invNatAdd k t) = B.invNatAdd k (m t)

variable {A : Ops α} {B : Ops β} {m : α → β} (h : A.Hom B m)

private def mapFive (m : α → β) (v : α × α × α × α × α) : β × β × β × β × β :=
  (m v.1, m v.2.1, m v.2.2.1, m v.2.2.2.1, m v.2.2.2.2)

def Coordinates.map (m : α → β) (v : Coordinates α) : Coordinates β :=
  ⟨m v.x1, m v.y1, m v.z1, m v.x2, m v.z2, m v.x3, m v.y3, m v.z3⟩

def Invariants.map (m : α → β) (v : Invariants α) : Invariants β :=
  ⟨m v.g01, m v.g02, m v.g03, m v.g12, m v.g13, m v.g23, m v.d012, m v.d013, m v.d023, m v.d123⟩

def Geometry.map (m : α → β) (v : Geometry α) : Geometry β :=
  ⟨m v.phi, m v.f1, m v.f2, m v.f3, m v.f4, m v.det⟩

set_option maxHeartbeats 1200000

private theorem map_pickPairOdd (d : Bool) (s t : α) :
    m (pickPairOdd A d s t) = pickPairOdd B d (m s) (m t) := by
  cases d <;> simp only [pickPairOdd, pairOddExpanded, pairOdd, h.coord, h.add, h.sub, h.neg, h.mul, h.sq, h.scaleNat, h.scaleInt, h.constInt,
    h.constRat, h.scaleRat, h.anchor, h.scaleAnchor, h.invOneAdd, h.invNatAdd]

private theorem map_pickPairSym (d : Bool) (u s t : α) :
    m (pickPairSym A d u s t) = pickPairSym B d (m u) (m s) (m t) := by
  cases d <;> simp only [pickPairSym, pairSymExpanded, pairSym, h.coord, h.add, h.sub, h.neg, h.mul, h.sq, h.scaleNat, h.scaleInt, h.constInt,
    h.constRat, h.scaleRat, h.anchor, h.scaleAnchor, h.invOneAdd, h.invNatAdd]

private theorem map_oddHorner (v0 v1 v2 v3 v4 v5 : Int) (tij tij2 s1 pr : α) :
    m (oddHorner A v0 v1 v2 v3 v4 v5 tij tij2 s1 pr) = oddHorner B v0 v1 v2 v3 v4 v5 (m tij) (m tij2) (m s1) (m pr) := by
  simp only [oddHorner, h.coord, h.add, h.sub, h.neg, h.mul, h.sq, h.scaleNat, h.scaleInt, h.constInt,
    h.constRat, h.scaleRat, h.anchor, h.scaleAnchor, h.invOneAdd, h.invNatAdd]

private theorem map_edge4  (t t2 t3 : α) :
    m (edge4 A  t t2 t3) = edge4 B  (m t) (m t2) (m t3) := by
  simp only [edge4, h.coord, h.add, h.sub, h.neg, h.mul, h.sq, h.scaleNat, h.scaleInt, h.constInt,
    h.constRat, h.scaleRat, h.anchor, h.scaleAnchor, h.invOneAdd, h.invNatAdd]

private theorem map_edge5  (t t2 t3 : α) :
    m (edge5 A  t t2 t3) = edge5 B  (m t) (m t2) (m t3) := by
  simp only [edge5, h.coord, h.add, h.sub, h.neg, h.mul, h.sq, h.scaleNat, h.scaleInt, h.constInt,
    h.constRat, h.scaleRat, h.anchor, h.scaleAnchor, h.invOneAdd, h.invNatAdd]

private theorem map_third4  (tij tij2 s1 s2 s3 pr s1pr pr2 d s1d : α) :
    m (third4 A  tij tij2 s1 s2 s3 pr s1pr pr2 d s1d) = third4 B  (m tij) (m tij2) (m s1) (m s2) (m s3) (m pr) (m s1pr) (m pr2) (m d) (m s1d) := by
  simp only [third4, h.coord, h.add, h.sub, h.neg, h.mul, h.sq, h.scaleNat, h.scaleInt, h.constInt,
    h.constRat, h.scaleRat, h.anchor, h.scaleAnchor, h.invOneAdd, h.invNatAdd]

private theorem map_third5  (tij tij2 s1 s2 s3 pr s1pr pr2 d s1d : α) :
    m (third5 A  tij tij2 s1 s2 s3 pr s1pr pr2 d s1d) = third5 B  (m tij) (m tij2) (m s1) (m s2) (m s3) (m pr) (m s1pr) (m pr2) (m d) (m s1d) := by
  simp only [third5, h.coord, h.add, h.sub, h.neg, h.mul, h.sq, h.scaleNat, h.scaleInt, h.constInt,
    h.constRat, h.scaleRat, h.anchor, h.scaleAnchor, h.invOneAdd, h.invNatAdd]

private theorem map_p4Half  (t : α) :
    m (p4Half A  t) = p4Half B  (m t) := by
  simp only [p4Half, h.coord, h.add, h.sub, h.neg, h.mul, h.sq, h.scaleNat, h.scaleInt, h.constInt,
    h.constRat, h.scaleRat, h.anchor, h.scaleAnchor, h.invOneAdd, h.invNatAdd]

private theorem map_p3  (t : α) :
    m (p3 A  t) = p3 B  (m t) := by
  simp only [p3, h.coord, h.add, h.sub, h.neg, h.mul, h.sq, h.scaleNat, h.scaleInt, h.constInt,
    h.constRat, h.scaleRat, h.anchor, h.scaleAnchor, h.invOneAdd, h.invNatAdd]

private theorem map_areaPolynomial  (t : α) :
    m (areaPolynomial A  t) = areaPolynomial B  (m t) := by
  simp only [areaPolynomial, h.coord, h.add, h.sub, h.neg, h.mul, h.sq, h.scaleNat, h.scaleInt, h.constInt,
    h.constRat, h.scaleRat, h.anchor, h.scaleAnchor, h.invOneAdd, h.invNatAdd]

private theorem map_pair (d1 d2 d3 d4 d5 : Bool)
    (tij tij2 tij3 tac tac2 tac3 tbc tbc2 tbc3 dc dc2 tad tad2 tad3 tbd tbd2 tbd3 dd dd2 : α) :
    mapFive m (pairHorner A d1 d2 d3 d4 d5 tij tij2 tij3 tac tac2 tac3 tbc tbc2 tbc3 dc dc2 tad tad2 tad3 tbd tbd2 tbd3 dd dd2) =
      pairHorner B d1 d2 d3 d4 d5 (m tij) (m tij2) (m tij3) (m tac) (m tac2) (m tac3) (m tbc) (m tbc2) (m tbc3) (m dc)
        (m dc2) (m tad) (m tad2) (m tad3) (m tbd) (m tbd2) (m tbd3) (m dd) (m dd2) := by
  simp only [mapFive, pairHorner, map_pickPairOdd h,
    map_pickPairSym h,
    map_oddHorner h,
    map_edge4 h,
    map_edge5 h,
    map_third4 h,
    map_third5 h, h.coord, h.add, h.sub, h.neg, h.mul, h.sq, h.scaleNat, h.scaleInt, h.constInt,
    h.constRat, h.scaleRat, h.anchor, h.scaleAnchor, h.invOneAdd, h.invNatAdd]

private theorem map_pair1 (d1 d2 d3 d4 d5 : Bool)
    (tij tij2 tij3 tac tac2 tac3 tbc tbc2 tbc3 dc dc2 tad tad2 tad3 tbd tbd2 tbd3 dd dd2 : α) :
    m (pairHorner A d1 d2 d3 d4 d5 tij tij2 tij3 tac tac2 tac3 tbc tbc2 tbc3 dc dc2 tad tad2 tad3 tbd tbd2 tbd3 dd dd2).1 =
      (pairHorner B d1 d2 d3 d4 d5 (m tij) (m tij2) (m tij3) (m tac) (m tac2) (m tac3) (m tbc) (m tbc2) (m tbc3) (m dc)
        (m dc2) (m tad) (m tad2) (m tad3) (m tbd) (m tbd2) (m tbd3) (m dd) (m dd2)).1 :=
  congrArg (fun v => v.1) (map_pair h d1 d2 d3 d4 d5 tij tij2 tij3 tac tac2 tac3 tbc tbc2 tbc3 dc dc2 tad tad2 tad3 tbd tbd2 tbd3 dd dd2)

private theorem map_pair2 (d1 d2 d3 d4 d5 : Bool)
    (tij tij2 tij3 tac tac2 tac3 tbc tbc2 tbc3 dc dc2 tad tad2 tad3 tbd tbd2 tbd3 dd dd2 : α) :
    m (pairHorner A d1 d2 d3 d4 d5 tij tij2 tij3 tac tac2 tac3 tbc tbc2 tbc3 dc dc2 tad tad2 tad3 tbd tbd2 tbd3 dd dd2).2.1 =
      (pairHorner B d1 d2 d3 d4 d5 (m tij) (m tij2) (m tij3) (m tac) (m tac2) (m tac3) (m tbc) (m tbc2) (m tbc3) (m dc)
        (m dc2) (m tad) (m tad2) (m tad3) (m tbd) (m tbd2) (m tbd3) (m dd) (m dd2)).2.1 :=
  congrArg (fun v => v.2.1) (map_pair h d1 d2 d3 d4 d5 tij tij2 tij3 tac tac2 tac3 tbc tbc2 tbc3 dc dc2 tad tad2 tad3 tbd tbd2 tbd3 dd dd2)

private theorem map_pair3 (d1 d2 d3 d4 d5 : Bool)
    (tij tij2 tij3 tac tac2 tac3 tbc tbc2 tbc3 dc dc2 tad tad2 tad3 tbd tbd2 tbd3 dd dd2 : α) :
    m (pairHorner A d1 d2 d3 d4 d5 tij tij2 tij3 tac tac2 tac3 tbc tbc2 tbc3 dc dc2 tad tad2 tad3 tbd tbd2 tbd3 dd dd2).2.2.1 =
      (pairHorner B d1 d2 d3 d4 d5 (m tij) (m tij2) (m tij3) (m tac) (m tac2) (m tac3) (m tbc) (m tbc2) (m tbc3) (m dc)
        (m dc2) (m tad) (m tad2) (m tad3) (m tbd) (m tbd2) (m tbd3) (m dd) (m dd2)).2.2.1 :=
  congrArg (fun v => v.2.2.1) (map_pair h d1 d2 d3 d4 d5 tij tij2 tij3 tac tac2 tac3 tbc tbc2 tbc3 dc dc2 tad tad2 tad3 tbd tbd2 tbd3 dd dd2)

private theorem map_pair4 (d1 d2 d3 d4 d5 : Bool)
    (tij tij2 tij3 tac tac2 tac3 tbc tbc2 tbc3 dc dc2 tad tad2 tad3 tbd tbd2 tbd3 dd dd2 : α) :
    m (pairHorner A d1 d2 d3 d4 d5 tij tij2 tij3 tac tac2 tac3 tbc tbc2 tbc3 dc dc2 tad tad2 tad3 tbd tbd2 tbd3 dd dd2).2.2.2.1 =
      (pairHorner B d1 d2 d3 d4 d5 (m tij) (m tij2) (m tij3) (m tac) (m tac2) (m tac3) (m tbc) (m tbc2) (m tbc3) (m dc)
        (m dc2) (m tad) (m tad2) (m tad3) (m tbd) (m tbd2) (m tbd3) (m dd) (m dd2)).2.2.2.1 :=
  congrArg (fun v => v.2.2.2.1) (map_pair h d1 d2 d3 d4 d5 tij tij2 tij3 tac tac2 tac3 tbc tbc2 tbc3 dc dc2 tad tad2 tad3 tbd tbd2 tbd3 dd dd2)

private theorem map_pair5 (d1 d2 d3 d4 d5 : Bool)
    (tij tij2 tij3 tac tac2 tac3 tbc tbc2 tbc3 dc dc2 tad tad2 tad3 tbd tbd2 tbd3 dd dd2 : α) :
    m (pairHorner A d1 d2 d3 d4 d5 tij tij2 tij3 tac tac2 tac3 tbc tbc2 tbc3 dc dc2 tad tad2 tad3 tbd tbd2 tbd3 dd dd2).2.2.2.2 =
      (pairHorner B d1 d2 d3 d4 d5 (m tij) (m tij2) (m tij3) (m tac) (m tac2) (m tac3) (m tbc) (m tbc2) (m tbc3) (m dc)
        (m dc2) (m tad) (m tad2) (m tad3) (m tbd) (m tbd2) (m tbd3) (m dd) (m dd2)).2.2.2.2 :=
  congrArg (fun v => v.2.2.2.2) (map_pair h d1 d2 d3 d4 d5 tij tij2 tij3 tac tac2 tac3 tbc tbc2 tbc3 dc dc2 tad tad2 tad3 tbd tbd2 tbd3 dd dd2)

theorem map_coordinates (b : Bool) :
    (coordinates A b).map m = coordinates B b := by
  cases b <;> simp only [coordinates, Coordinates.map, Bool.false_eq_true,
    Bool.true_eq, if_true, if_false, h.coord, h.add, h.sub, h.neg, h.mul, h.sq, h.scaleNat, h.scaleInt, h.constInt,
    h.constRat, h.scaleRat, h.anchor, h.scaleAnchor, h.invOneAdd, h.invNatAdd]

theorem map_invariants (c : Coordinates α) :
    (invariants A c).map m = invariants B (c.map m) := by
  simp only [invariants, Invariants.map, Coordinates.map, h.coord, h.add, h.sub, h.neg, h.mul, h.sq, h.scaleNat, h.scaleInt, h.constInt,
    h.constRat, h.scaleRat, h.anchor, h.scaleAnchor, h.invOneAdd, h.invNatAdd]

theorem map_separator (v : Invariants α) :
    m (separator A v) = separator B (v.map m) := by
  simp only [separator, Invariants.map, map_pair1 h, map_pair2 h, map_pair3 h,
    map_pair4 h, map_pair5 h, h.coord, h.add, h.sub, h.neg, h.mul, h.sq, h.scaleNat, h.scaleInt, h.constInt,
    h.constRat, h.scaleRat, h.anchor, h.scaleAnchor, h.invOneAdd, h.invNatAdd]


private theorem map_Coordinates_x1 (b : Bool) :
    m (coordinates A b).x1 = (coordinates B b).x1 :=
  congrArg Coordinates.x1 (map_coordinates h b)
private theorem map_Coordinates_y1 (b : Bool) :
    m (coordinates A b).y1 = (coordinates B b).y1 :=
  congrArg Coordinates.y1 (map_coordinates h b)
private theorem map_Coordinates_z1 (b : Bool) :
    m (coordinates A b).z1 = (coordinates B b).z1 :=
  congrArg Coordinates.z1 (map_coordinates h b)
private theorem map_Coordinates_x2 (b : Bool) :
    m (coordinates A b).x2 = (coordinates B b).x2 :=
  congrArg Coordinates.x2 (map_coordinates h b)
private theorem map_Coordinates_z2 (b : Bool) :
    m (coordinates A b).z2 = (coordinates B b).z2 :=
  congrArg Coordinates.z2 (map_coordinates h b)
private theorem map_Coordinates_x3 (b : Bool) :
    m (coordinates A b).x3 = (coordinates B b).x3 :=
  congrArg Coordinates.x3 (map_coordinates h b)
private theorem map_Coordinates_y3 (b : Bool) :
    m (coordinates A b).y3 = (coordinates B b).y3 :=
  congrArg Coordinates.y3 (map_coordinates h b)
private theorem map_Coordinates_z3 (b : Bool) :
    m (coordinates A b).z3 = (coordinates B b).z3 :=
  congrArg Coordinates.z3 (map_coordinates h b)

private theorem map_Invariants_g01 (c : Coordinates α) :
    m (invariants A c).g01 = (invariants B (c.map m)).g01 :=
  congrArg Invariants.g01 (map_invariants h c)
private theorem map_Invariants_g02 (c : Coordinates α) :
    m (invariants A c).g02 = (invariants B (c.map m)).g02 :=
  congrArg Invariants.g02 (map_invariants h c)
private theorem map_Invariants_g03 (c : Coordinates α) :
    m (invariants A c).g03 = (invariants B (c.map m)).g03 :=
  congrArg Invariants.g03 (map_invariants h c)
private theorem map_Invariants_g12 (c : Coordinates α) :
    m (invariants A c).g12 = (invariants B (c.map m)).g12 :=
  congrArg Invariants.g12 (map_invariants h c)
private theorem map_Invariants_g13 (c : Coordinates α) :
    m (invariants A c).g13 = (invariants B (c.map m)).g13 :=
  congrArg Invariants.g13 (map_invariants h c)
private theorem map_Invariants_g23 (c : Coordinates α) :
    m (invariants A c).g23 = (invariants B (c.map m)).g23 :=
  congrArg Invariants.g23 (map_invariants h c)
private theorem map_Invariants_d012 (c : Coordinates α) :
    m (invariants A c).d012 = (invariants B (c.map m)).d012 :=
  congrArg Invariants.d012 (map_invariants h c)
private theorem map_Invariants_d013 (c : Coordinates α) :
    m (invariants A c).d013 = (invariants B (c.map m)).d013 :=
  congrArg Invariants.d013 (map_invariants h c)
private theorem map_Invariants_d023 (c : Coordinates α) :
    m (invariants A c).d023 = (invariants B (c.map m)).d023 :=
  congrArg Invariants.d023 (map_invariants h c)
private theorem map_Invariants_d123 (c : Coordinates α) :
    m (invariants A c).d123 = (invariants B (c.map m)).d123 :=
  congrArg Invariants.d123 (map_invariants h c)

theorem map_geometry (b : Bool) :
    (geometry A b).map m = geometry B b := by
  simp only [geometry, Geometry.map, map_separator h, map_invariants h, map_coordinates h,
    map_Coordinates_x1 h,
    map_Coordinates_y1 h,
    map_Coordinates_z1 h,
    map_Coordinates_x2 h,
    map_Coordinates_z2 h,
    map_Coordinates_x3 h,
    map_Coordinates_y3 h,
    map_Coordinates_z3 h,
    map_Invariants_g01 h,
    map_Invariants_g02 h,
    map_Invariants_g03 h,
    map_Invariants_g12 h,
    map_Invariants_g13 h,
    map_Invariants_g23 h,
    map_Invariants_d012 h,
    map_Invariants_d013 h,
    map_Invariants_d023 h,
    map_Invariants_d123 h, h.coord, h.add, h.sub, h.neg, h.mul, h.sq, h.scaleNat, h.scaleInt, h.constInt,
    h.constRat, h.scaleRat, h.anchor, h.scaleAnchor, h.invOneAdd, h.invNatAdd]

theorem map_localArea (b : Bool) (g : Geometry α) :
    m (localArea A b g) = localArea B b (g.map m) := by
  cases b <;> simp only [localArea, Geometry.map, Bool.false_eq_true, Bool.true_eq, if_true, if_false,
    map_p4Half h, map_p3 h, map_areaPolynomial h, h.coord, h.add, h.sub, h.neg, h.mul, h.sq, h.scaleNat, h.scaleInt, h.constInt,
    h.constRat, h.scaleRat, h.anchor, h.scaleAnchor, h.invOneAdd, h.invNatAdd]

theorem map_objective (b : Bool) : m (objective A b) = objective B b := by
  have hg := map_geometry h b
  have hphi := congrArg Geometry.phi hg
  have hdet := congrArg Geometry.det hg
  change m (geometry A b).phi = (geometry B b).phi at hphi
  change m (geometry A b).det = (geometry B b).det at hdet
  simp only [objective, h.sub, h.mul, h.sq, map_localArea h, hg, hphi, hdet]

end Protect4.ChartCertificate
