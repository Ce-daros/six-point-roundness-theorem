import Protect4.ChartCertificateObjective

/-! Exact first variations of the local polynomial objectives at both octahedral representatives. -/

namespace Protect4.ChartCertificate

section FirstVariation

/-- The value and first derivative of a curve at the origin. -/
private structure Tangent (f : ℝ → ℝ) (value slope : ℝ) : Prop where
  value_eq : f 0 = value
  deriv : HasDerivAt f slope 0

private theorem Tangent.const (a : ℝ) : Tangent (fun _ => a) a 0 :=
  ⟨rfl, hasDerivAt_const _ _⟩

private theorem Tangent.id : Tangent (fun t => t) 0 1 := ⟨rfl, hasDerivAt_id _⟩

variable {f g : ℝ → ℝ} {a b c d : ℝ}

private theorem Tangent.add (h : Tangent f a b) (k : Tangent g c d) :
    Tangent (fun t => f t + g t) (a + c) (b + d) :=
  ⟨congrArg₂ _ h.value_eq k.value_eq, h.deriv.add k.deriv⟩

private theorem Tangent.sub (h : Tangent f a b) (k : Tangent g c d) :
    Tangent (fun t => f t - g t) (a - c) (b - d) :=
  ⟨congrArg₂ _ h.value_eq k.value_eq, h.deriv.sub k.deriv⟩

private theorem Tangent.neg (h : Tangent f a b) : Tangent (fun t => -f t) (-a) (-b) :=
  ⟨congrArg _ h.value_eq, h.deriv.neg⟩

private theorem Tangent.mul (h : Tangent f a b) (k : Tangent g c d) :
    Tangent (fun t => f t * g t) (a * c) (b * c + a * d) :=
  ⟨congrArg₂ _ h.value_eq k.value_eq, by
    simpa only [h.value_eq, k.value_eq] using h.deriv.fun_mul k.deriv⟩

private theorem Tangent.div (h : Tangent f a b) (k : Tangent g c d) (hpos : c ≠ 0) :
    Tangent (fun t => f t / g t) (a / c) ((b * c - a * d) / c ^ 2) :=
  ⟨congrArg₂ _ h.value_eq k.value_eq, by
    simpa only [h.value_eq, k.value_eq] using h.deriv.fun_div k.deriv (k.value_eq ▸ hpos)⟩

private theorem Tangent.pow (h : Tangent f a b) (n : ℕ) :
    Tangent (fun t => f t ^ n) (a ^ n) (n * a ^ (n - 1) * b) :=
  ⟨congrArg (· ^ n) h.value_eq, by simpa only [h.value_eq] using h.deriv.fun_pow n⟩

private theorem Tangent.adjust {a' b' : ℝ} (h : Tangent f a b) (hc : a = a') (hl : b = b') :
    Tangent f a' b' := hc ▸ hl ▸ h

private def ray (v : Fin 5 → ℝ) (s : ℝ) (i : Fin 5) : ℝ := s * v i

private theorem tangent_ray (v : Fin 5 → ℝ) (i : Fin 5) :
    Tangent (fun s => ray v s i) 0 (v i) := by
  simpa [ray] using Tangent.id.mul (Tangent.const (v i))

local macro "tangent_expr" : tactic =>
  `(tactic| repeat' first
    | assumption
    | exact Tangent.const _
    | exact Tangent.id
    | exact tangent_ray _ _
    | apply Tangent.add
    | apply Tangent.sub
    | apply Tangent.neg
    | apply Tangent.div
    | apply Tangent.pow
    | apply Tangent.mul
    | positivity)

local macro "first_variation" : tactic =>
  `(tactic| refine Tangent.adjust (by tangent_expr) ?_ ?_ <;> norm_num <;> ring)

private structure VectorTangent (f : ℝ → Vec3) (a b : Vec3) : Prop where
  x : Tangent (fun t => (f t).x) a.x b.x
  y : Tangent (fun t => (f t).y) a.y b.y
  z : Tangent (fun t => (f t).z) a.z b.z

private def vecAdd (a b : Vec3) : Vec3 := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩

private theorem VectorTangent.sub {P Q : ℝ → Vec3} {a b c d : Vec3}
    (h : VectorTangent P a b) (k : VectorTangent Q c d) :
    VectorTangent (fun t => P t - Q t) (a - c) (b - d) :=
  ⟨h.x.sub k.x, h.y.sub k.y, h.z.sub k.z⟩

private theorem VectorTangent.dot {P Q : ℝ → Vec3} {a b c d : Vec3}
    (h : VectorTangent P a b) (k : VectorTangent Q c d) :
    Tangent (fun t => (P t).dot (Q t)) (a.dot c) (b.dot c + a.dot d) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨kx, ky, kz⟩ := k
  unfold Vec3.dot
  first_variation

private theorem VectorTangent.cross {P Q : ℝ → Vec3} {a b c d : Vec3}
    (h : VectorTangent P a b) (k : VectorTangent Q c d) :
    VectorTangent (fun t => (P t).cross (Q t)) (a.cross c) (vecAdd (b.cross c) (a.cross d)) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨kx, ky, kz⟩ := k
  constructor <;> dsimp only [Vec3.cross, vecAdd] <;> first_variation

private theorem VectorTangent.det {P Q R : ℝ → Vec3} {a b c d e f : Vec3}
    (h : VectorTangent P a b) (k : VectorTangent Q c d) (m : VectorTangent R e f) :
    Tangent (fun t => det3 (P t) (Q t) (R t)) (det3 a c e)
      (det3 b c e + det3 a d e + det3 a c f) := by
  obtain ⟨hx, hy, hz⟩ := h
  obtain ⟨kx, ky, kz⟩ := k
  obtain ⟨mx, my, mz⟩ := m
  unfold det3
  first_variation

private theorem VectorTangent.face {P Q R : ℝ → Vec3} {a b c d e f : Vec3}
    (h : VectorTangent P a b) (k : VectorTangent Q c d) (m : VectorTangent R e f) :
    Tangent (fun t => faceSq (P t) (Q t) (R t)) (faceSq a c e)
      (2 * ((c - a).cross (e - a)).dot
        (vecAdd ((d - b).cross (e - a)) ((c - a).cross (f - b)))) := by
  have hc := (k.sub h).cross (m.sub h)
  have self_dot (u : Vec3) : u.normSq = u.dot u := by simp [Vec3.normSq, Vec3.dot, sq]
  simp only [faceSq, self_dot]
  apply Tangent.adjust (hc.dot hc)
  · rfl
  · simp only [Vec3.dot]
    ring

private def chartBase (atT0 : Bool) : Fin 4 → Vec3 :=
  ![⟨0, 0, 1⟩, ⟨0, 0, -1⟩, ⟨1, 0, 0⟩, if atT0 then ⟨-1, 0, 0⟩ else ⟨0, 1, 0⟩]

private def chartVelocity (atT0 : Bool) (v : Fin 5 → ℝ) : Fin 4 → Vec3 :=
  ![⟨0, 0, 0⟩, ⟨2 * v 0, 2 * v 1, 0⟩, ⟨0, 0, 2 * v 2⟩,
    if atT0 then ⟨0, v 3, v 4⟩ else ⟨2 * v 3, 0, 2 * v 4⟩]

private theorem points_tangent (atT0 : Bool) (v : Fin 5 → ℝ) (i : Fin 4) :
    VectorTangent (fun s => points atT0 (ray v s) i) (chartBase atT0 i)
      (chartVelocity atT0 v i) := by
  cases atT0 <;> fin_cases i <;> constructor <;>
    dsimp [points, chartBase, chartVelocity, chart5S] <;> first_variation


local macro "chart_expr" : tactic =>
  `(tactic| repeat' first
    | assumption
    | exact (points_tangent _ _ _).dot (points_tangent _ _ _)
    | exact (points_tangent _ _ _).det (points_tangent _ _ _) (points_tangent _ _ _)
    | exact (points_tangent _ _ _).face (points_tangent _ _ _) (points_tangent _ _ _)
    | exact Tangent.const _
    | apply Tangent.add
    | apply Tangent.sub
    | apply Tangent.neg
    | apply Tangent.div
    | apply Tangent.pow
    | apply Tangent.mul
    | positivity)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000


private theorem h1_tangent (atT0 : Bool) (v : Fin 5 → ℝ) :
    Tangent (fun s => let P := points atT0 (ray v s); h1 (P 0) (P 1) (P 2) (P 3))
      (if atT0 then 0 else 0)
      (if atT0 then 0 else (1797440) * v 0 + (1797440) * v 1 + (-957760) * v 3) := by
  dsimp only [h1, quadSumOdd, pairTermOdd, T1Odd, gOdd1]
  apply Tangent.adjust
  · chart_expr
  all_goals cases atT0 <;>
    norm_num [chartBase, chartVelocity, Vec3.dot, det3] <;> ring

private theorem h2_tangent (atT0 : Bool) (v : Fin 5 → ℝ) :
    Tangent (fun s => let P := points atT0 (ray v s); h2 (P 0) (P 1) (P 2) (P 3))
      (if atT0 then 0 else 0)
      (if atT0 then 0 else ((932960 / 3)) * v 0 + ((932960 / 3)) * v 1 + ((-495488 / 3)) * v 3) := by
  dsimp only [h2, quadSumOdd, pairTermOdd, T2Odd, gOdd2]
  apply Tangent.adjust
  · chart_expr
  all_goals cases atT0 <;>
    norm_num [chartBase, chartVelocity, Vec3.dot, det3] <;> ring

private theorem h3_tangent (atT0 : Bool) (v : Fin 5 → ℝ) :
    Tangent (fun s => let P := points atT0 (ray v s); h3 (P 0) (P 1) (P 2) (P 3))
      (if atT0 then 0 else 0)
      (if atT0 then 0 else (691160) * v 0 + (691160) * v 1 + (-789728) * v 3) := by
  dsimp only [h3, quadSumOdd, pairTermOdd, T3Odd, gOdd3]
  apply Tangent.adjust
  · chart_expr
  all_goals cases atT0 <;>
    norm_num [chartBase, chartVelocity, Vec3.dot, det3] <;> ring

private theorem h4_tangent (atT0 : Bool) (v : Fin 5 → ℝ) :
    Tangent (fun s => let P := points atT0 (ray v s); h4 (P 0) (P 1) (P 2) (P 3))
      (if atT0 then (3564544 / 3) else (-891136 / 3))
      (if atT0 then 0 else ((26432 / 3)) * v 0 + ((26432 / 3)) * v 1 + ((-2341120 / 3)) * v 3) := by
  dsimp only [h4, quadSum, pairTerm, T4Sym, E4Sym, hSym4, fSym4]
  apply Tangent.adjust
  · chart_expr
  all_goals cases atT0 <;>
    norm_num [chartBase, chartVelocity, Vec3.dot, det3] <;> ring

private theorem h5_tangent (atT0 : Bool) (v : Fin 5 → ℝ) :
    Tangent (fun s => let P := points atT0 (ray v s); h5 (P 0) (P 1) (P 2) (P 3))
      (if atT0 then 192 else -48)
      (if atT0 then 0 else (17600) * v 0 + (17600) * v 1 + (-38912) * v 3) := by
  dsimp only [h5, quadSum, pairTerm, T5Sym, E5Sym, hSym5, fSym5]
  apply Tangent.adjust
  · chart_expr
  all_goals cases atT0 <;>
    norm_num [chartBase, chartVelocity, Vec3.dot, det3] <;> ring

end FirstVariation

end Protect4.ChartCertificate
