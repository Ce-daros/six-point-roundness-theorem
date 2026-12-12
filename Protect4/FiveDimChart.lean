import Protect4.GramScore
import Protect4.Octahedron

/-! Two rational stereographic 5D charts covering all four-point configurations on `S^2`
modulo `O(3) × S_4`, exact dot characterizations of the octahedral representatives `T_1` and `T_0`,
and the six-point equality rigidity theorem for configurations with pairwise dot products
in `{0, -1}`. -/

namespace Protect4

/-- Southern-hemisphere rational stereographic 5D chart (`z₁ ≤ 0` when `u₁² + v₁² ≤ 1`). -/
noncomputable def chart5S (u1 v1 t2 u3 v3 : ℝ) : Fin 4 → Vec3 :=
  let d1 := 1 + u1 ^ 2 + v1 ^ 2
  let d2 := 1 + t2 ^ 2
  let d3 := 1 + u3 ^ 2 + v3 ^ 2
  ![⟨0, 0, 1⟩,
    ⟨2 * u1 / d1, 2 * v1 / d1, (u1 ^ 2 + v1 ^ 2 - 1) / d1⟩,
    ⟨(1 - t2 ^ 2) / d2, 0, 2 * t2 / d2⟩,
    ⟨2 * u3 / d3, (1 - u3 ^ 2 - v3 ^ 2) / d3, 2 * v3 / d3⟩]

/-- Northern-hemisphere rational stereographic 5D chart (`z₁ ≥ 0` when `u₁² + v₁² ≤ 1`). -/
noncomputable def chart5N (u1 v1 t2 u3 v3 : ℝ) : Fin 4 → Vec3 :=
  let d1 := 1 + u1 ^ 2 + v1 ^ 2
  let d2 := 1 + t2 ^ 2
  let d3 := 1 + u3 ^ 2 + v3 ^ 2
  ![⟨0, 0, 1⟩,
    ⟨2 * u1 / d1, 2 * v1 / d1, (1 - u1 ^ 2 - v1 ^ 2) / d1⟩,
    ⟨(1 - t2 ^ 2) / d2, 0, 2 * t2 / d2⟩,
    ⟨2 * u3 / d3, (1 - u3 ^ 2 - v3 ^ 2) / d3, 2 * v3 / d3⟩]

/-- Symmetry-breaking inequalities on a four-point configuration in `ℝ³`. -/
def Sym5 (P : Fin 4 → Vec3) : Prop :=
  (P 0).dot (P 1) ≤ (P 0).dot (P 2) ∧
  (P 0).dot (P 1) ≤ (P 0).dot (P 3) ∧
  (P 0).dot (P 1) ≤ (P 1).dot (P 2) ∧
  (P 0).dot (P 1) ≤ (P 1).dot (P 3) ∧
  (P 0).dot (P 1) ≤ (P 2).dot (P 3) ∧
  (P 1).dot (P 2) + (P 1).dot (P 3) ≤ (P 0).dot (P 2) + (P 0).dot (P 3) ∧
  ((P 0).dot (P 2)) ^ 2 ≤ ((P 0).dot (P 3)) ^ 2

/-- Symmetry-broken 5D domain for the southern chart `chart5S`. -/
def InDomain5S (u1 v1 t2 u3 v3 : ℝ) : Prop :=
  u1 ^ 2 + v1 ^ 2 ≤ 1 ∧ -1 ≤ t2 ∧ t2 ≤ 1 ∧ u3 ^ 2 + v3 ^ 2 ≤ 1 ∧
    Sym5 (chart5S u1 v1 t2 u3 v3)

/-- Symmetry-broken 5D domain for the northern chart `chart5N`. -/
def InDomain5N (u1 v1 t2 u3 v3 : ℝ) : Prop :=
  u1 ^ 2 + v1 ^ 2 ≤ 1 ∧ 0 ≤ t2 ∧ t2 ≤ 1 ∧ u3 ^ 2 + v3 ^ 2 ≤ 1 ∧ 0 ≤ v3 ∧
    Sym5 (chart5N u1 v1 t2 u3 v3)

theorem chart5S_unit (u1 v1 t2 u3 v3 : ℝ) (i : Fin 4) :
    (chart5S u1 v1 t2 u3 v3 i).normSq = 1 := by
  have hd1 : (1 + u1 ^ 2 + v1 ^ 2 : ℝ) ≠ 0 := by positivity
  have hd2 : (1 + t2 ^ 2 : ℝ) ≠ 0 := by positivity
  have hd3 : (1 + u3 ^ 2 + v3 ^ 2 : ℝ) ≠ 0 := by positivity
  fin_cases i
  · norm_num [chart5S, Vec3.normSq]
  · dsimp [chart5S, Vec3.normSq]
    field_simp [hd1]
    ring
  · dsimp [chart5S, Vec3.normSq]
    field_simp [hd2]
    ring
  · dsimp [chart5S, Vec3.normSq]
    field_simp [hd3]
    ring

theorem chart5N_unit (u1 v1 t2 u3 v3 : ℝ) (i : Fin 4) :
    (chart5N u1 v1 t2 u3 v3 i).normSq = 1 := by
  have hd1 : (1 + u1 ^ 2 + v1 ^ 2 : ℝ) ≠ 0 := by positivity
  have hd2 : (1 + t2 ^ 2 : ℝ) ≠ 0 := by positivity
  have hd3 : (1 + u3 ^ 2 + v3 ^ 2 : ℝ) ≠ 0 := by positivity
  fin_cases i
  · norm_num [chart5N, Vec3.normSq]
  · dsimp [chart5N, Vec3.normSq]
    field_simp [hd1]
    ring
  · dsimp [chart5N, Vec3.normSq]
    field_simp [hd2]
    ring
  · dsimp [chart5N, Vec3.normSq]
    field_simp [hd3]
    ring

/-- Any two unit-sphere tetrahedra with identical pairwise dot products have the same score. -/
theorem tetScore_eq_of_dot_eq {x y : Fin 4 → Vec3}
    (hx : ∀ i, (x i).normSq = 1) (hy : ∀ i, (y i).normSq = 1)
    (hdot : ∀ i j, (x i).dot (x j) = (y i).dot (y j)) :
    tetScore (x 0) (x 1) (x 2) (x 3) = tetScore (y 0) (y 1) (y 2) (y 3) := by
  rw [tetScore_eq_edge_formula, tetScore_eq_edge_formula]
  simp only [sqDist_eq_two_sub_twice_dot (hx _) (hx _),
    sqDist_eq_two_sub_twice_dot (hy _) (hy _), hdot]

/-- Helper: symmetry of `Sym5` under equal pairwise dot products. -/
private lemma sym5_of_dot_eq {P Q : Fin 4 → Vec3}
    (hdot : ∀ i j, (P i).dot (P j) = (Q i).dot (Q j)) (hP : Sym5 P) : Sym5 Q := by
  rcases hP with ⟨h02, h03, h12, h13, h23, hsum, hsq⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [← hdot] <;> assumption

/-- Helper: `Vec3.dot` is commutative. -/
private lemma vdot_comm (a b : Vec3) : a.dot b = b.dot a := by
  simp only [Vec3.dot]; ring

/-- Parseval identity for an orthonormal triple in `ℝ³`. -/
private lemma orthonormal_parseval {b1 b2 b3 : Vec3}
    (h1 : b1.normSq = 1) (h2 : b2.normSq = 1) (h3 : b3.normSq = 1)
    (h12 : b1.dot b2 = 0) (h13 : b1.dot b3 = 0) (h23 : b2.dot b3 = 0)
    (p q : Vec3) :
    p.dot b1 * q.dot b1 + p.dot b2 * q.dot b2 + p.dot b3 * q.dot b3 = p.dot q := by
  let s := det3 b1 b2 b3
  have hs2 : s ^ 2 = 1 := by
    have h := det3_sq_eq_gramDelta h1 h2 h3
    rw [h12, h13, h23] at h
    simpa [s, gramDelta] using h
  -- Show b2 × b3 = s • b1, b3 × b1 = s • b2, b1 × b2 = s • b3 via zero squared norm!
  have hcr1 : (b2.cross b3).x = s * b1.x ∧ (b2.cross b3).y = s * b1.y ∧
      (b2.cross b3).z = s * b1.z := by
    have hns : (b2.cross b3).normSq = 1 := by
      rw [cross_normSq, h2, h3, h23]; norm_num
    have hdt : (b2.cross b3).dot b1 = s := by
      simp only [s, det3, Vec3.cross, Vec3.dot]; ring
    have hsum : ((b2.cross b3).x - s * b1.x) ^ 2 + ((b2.cross b3).y - s * b1.y) ^ 2 +
        ((b2.cross b3).z - s * b1.z) ^ 2 = 0 := by
      have hid : ((b2.cross b3).x - s * b1.x) ^ 2 + ((b2.cross b3).y - s * b1.y) ^ 2 +
          ((b2.cross b3).z - s * b1.z) ^ 2 =
          (b2.cross b3).normSq - 2 * s * (b2.cross b3).dot b1 + s ^ 2 * b1.normSq := by
        simp only [Vec3.normSq, Vec3.dot]; ring
      rw [hid, hns, hdt, h1]; nlinarith only [hs2]
    exact ⟨by nlinarith only [hsum, sq_nonneg ((b2.cross b3).y - s * b1.y),
              sq_nonneg ((b2.cross b3).z - s * b1.z)],
           by nlinarith only [hsum, sq_nonneg ((b2.cross b3).x - s * b1.x),
              sq_nonneg ((b2.cross b3).z - s * b1.z)],
           by nlinarith only [hsum, sq_nonneg ((b2.cross b3).x - s * b1.x),
              sq_nonneg ((b2.cross b3).y - s * b1.y)]⟩
  have hcr2 : (b3.cross b1).x = s * b2.x ∧ (b3.cross b1).y = s * b2.y ∧
      (b3.cross b1).z = s * b2.z := by
    have hns : (b3.cross b1).normSq = 1 := by
      rw [cross_normSq, h3, h1, vdot_comm b3 b1, h13]; norm_num
    have hdt : (b3.cross b1).dot b2 = s := by
      simp only [s, det3, Vec3.cross, Vec3.dot]; ring
    have hsum : ((b3.cross b1).x - s * b2.x) ^ 2 + ((b3.cross b1).y - s * b2.y) ^ 2 +
        ((b3.cross b1).z - s * b2.z) ^ 2 = 0 := by
      have hid : ((b3.cross b1).x - s * b2.x) ^ 2 + ((b3.cross b1).y - s * b2.y) ^ 2 +
          ((b3.cross b1).z - s * b2.z) ^ 2 =
          (b3.cross b1).normSq - 2 * s * (b3.cross b1).dot b2 + s ^ 2 * b2.normSq := by
        simp only [Vec3.normSq, Vec3.dot]; ring
      rw [hid, hns, hdt, h2]; nlinarith only [hs2]
    exact ⟨by nlinarith only [hsum, sq_nonneg ((b3.cross b1).y - s * b2.y),
              sq_nonneg ((b3.cross b1).z - s * b2.z)],
           by nlinarith only [hsum, sq_nonneg ((b3.cross b1).x - s * b2.x),
              sq_nonneg ((b3.cross b1).z - s * b2.z)],
           by nlinarith only [hsum, sq_nonneg ((b3.cross b1).x - s * b2.x),
              sq_nonneg ((b3.cross b1).y - s * b2.y)]⟩
  have hcr3 : (b1.cross b2).x = s * b3.x ∧ (b1.cross b2).y = s * b3.y ∧
      (b1.cross b2).z = s * b3.z := by
    have hns : (b1.cross b2).normSq = 1 := by
      rw [cross_normSq, h1, h2, h12]; norm_num
    have hdt : (b1.cross b2).dot b3 = s := by
      simp only [s, det3, Vec3.cross, Vec3.dot]; ring
    have hsum : ((b1.cross b2).x - s * b3.x) ^ 2 + ((b1.cross b2).y - s * b3.y) ^ 2 +
        ((b1.cross b2).z - s * b3.z) ^ 2 = 0 := by
      have hid : ((b1.cross b2).x - s * b3.x) ^ 2 + ((b1.cross b2).y - s * b3.y) ^ 2 +
          ((b1.cross b2).z - s * b3.z) ^ 2 =
          (b1.cross b2).normSq - 2 * s * (b1.cross b2).dot b3 + s ^ 2 * b3.normSq := by
        simp only [Vec3.normSq, Vec3.dot]; ring
      rw [hid, hns, hdt, h3]; nlinarith only [hs2]
    exact ⟨by nlinarith only [hsum, sq_nonneg ((b1.cross b2).y - s * b3.y),
              sq_nonneg ((b1.cross b2).z - s * b3.z)],
           by nlinarith only [hsum, sq_nonneg ((b1.cross b2).x - s * b3.x),
              sq_nonneg ((b1.cross b2).z - s * b3.z)],
           by nlinarith only [hsum, sq_nonneg ((b1.cross b2).x - s * b3.x),
              sq_nonneg ((b1.cross b2).y - s * b3.y)]⟩
  -- Cramer expansion:
  -- s*(p·q) = (p·(b2×b3))(q·b1) + (p·(b3×b1))(q·b2) + (p·(b1×b2))(q·b3)
  have hcramer :
      s * p.dot q =
        p.dot (b2.cross b3) * q.dot b1 +
        p.dot (b3.cross b1) * q.dot b2 +
        p.dot (b1.cross b2) * q.dot b3 := by
    simp only [s, det3, Vec3.dot, Vec3.cross]; ring
  have hd1 : p.dot (b2.cross b3) = s * p.dot b1 := by
    simp only [Vec3.dot, hcr1.1, hcr1.2.1, hcr1.2.2]; ring
  have hd2 : p.dot (b3.cross b1) = s * p.dot b2 := by
    simp only [Vec3.dot, hcr2.1, hcr2.2.1, hcr2.2.2]; ring
  have hd3 : p.dot (b1.cross b2) = s * p.dot b3 := by
    simp only [Vec3.dot, hcr3.1, hcr3.2.1, hcr3.2.2]; ring
  rw [hd1, hd2, hd3] at hcramer
  have hsne : s ≠ 0 := by intro h0; rw [h0] at hs2; norm_num at hs2
  apply mul_left_cancel₀ hsne
  linarith only [hcramer]

/-- Every unit vector in `ℝ³` admits a unit vector orthogonal to it. -/
lemma exists_unit_orth (u : Vec3) :
    ∃ v : Vec3, v.normSq = 1 ∧ u.dot v = 0 := by
  by_cases hxy : u.x ^ 2 + u.y ^ 2 = 0
  · have hx : u.x = 0 := by nlinarith only [hxy, sq_nonneg u.y]
    have hy : u.y = 0 := by nlinarith only [hxy, sq_nonneg u.x]
    refine ⟨⟨1, 0, 0⟩, by norm_num [Vec3.normSq], by simp [Vec3.dot, hx, hy]⟩
  · have hpos : 0 < u.x ^ 2 + u.y ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hxy)
    let r := Real.sqrt (u.x ^ 2 + u.y ^ 2)
    have hr : 0 < r := Real.sqrt_pos.2 hpos
    have hr2 : r ^ 2 = u.x ^ 2 + u.y ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨⟨-u.y / r, u.x / r, 0⟩, ?_, ?_⟩
    · simp only [Vec3.normSq]
      field_simp [hr.ne']
      linarith only [hr2]
    · simp only [Vec3.dot]
      ring

/-- Build a permutation of `Fin 4` sending `0 ↦ i` and `1 ↦ j` for any `i ≠ j`. -/
private lemma exists_perm_01 {i j : Fin 4} (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j := by
  let τ₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 i
  have hne : τ₁.symm j ≠ 0 := by
    intro h0
    apply hij
    have := congrArg τ₁ h0
    simpa [τ₁] using this.symm
  let τ₂ : Equiv.Perm (Fin 4) := Equiv.swap 1 (τ₁.symm j)
  refine ⟨τ₂.trans τ₁, ?_, ?_⟩
  · have h0 : τ₂ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hne.symm
    simp [τ₁, h0]
  · simp [τ₁, τ₂]

/-- Every four-point configuration in `ℝ³` can be permuted to satisfy `Sym5`. -/
lemma exists_perm_sym5 (x : Fin 4 → Vec3) :
    ∃ σ : Equiv.Perm (Fin 4), Sym5 (x ∘ σ) := by
  let S : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hS : S.Nonempty := ⟨(0, 1), by simp [S]⟩
  obtain ⟨⟨i, j⟩, hijS, hmin⟩ := Finset.exists_min_image S (fun p => (x p.1).dot (x p.2)) hS
  have hij : i ≠ j := (Finset.mem_filter.mp hijS).2
  obtain ⟨σ₀, hσ₀0, hσ₀1⟩ := exists_perm_01 hij
  have hmin₀ (a b : Fin 4) (hab : a ≠ b) :
      (x (σ₀ 0)).dot (x (σ₀ 1)) ≤ (x (σ₀ a)).dot (x (σ₀ b)) := by
    rw [hσ₀0, hσ₀1]
    exact hmin (σ₀ a, σ₀ b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ₀.injective.ne hab⟩)
  -- Step 2: optionally swap 0 ↔ 1 to enforce `dot 1 2 + dot 1 3 ≤ dot 0 2 + dot 0 3`
  let σ₁ : Equiv.Perm (Fin 4) :=
    if (x (σ₀ 1)).dot (x (σ₀ 2)) + (x (σ₀ 1)).dot (x (σ₀ 3)) ≤
       (x (σ₀ 0)).dot (x (σ₀ 2)) + (x (σ₀ 0)).dot (x (σ₀ 3))
    then σ₀
    else (Equiv.swap 0 1).trans σ₀
  have hmin₁ (a b : Fin 4) (hab : a ≠ b) :
      (x (σ₁ 0)).dot (x (σ₁ 1)) ≤ (x (σ₁ a)).dot (x (σ₁ b)) := by
    by_cases hc :
        (x (σ₀ 1)).dot (x (σ₀ 2)) + (x (σ₀ 1)).dot (x (σ₀ 3)) ≤
        (x (σ₀ 0)).dot (x (σ₀ 2)) + (x (σ₀ 0)).dot (x (σ₀ 3))
    · simp only [σ₁, ite_eq_left hc]
      exact hmin₀ a b hab
    · simp only [σ₁, ite_eq_right hc, Equiv.trans_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      rw [vdot_comm (x (σ₀ 1)) (x (σ₀ 0))]
      exact hmin₀ _ _ ((Equiv.swap (0 : Fin 4) 1).injective.ne hab)
  have hsum₁ :
      (x (σ₁ 1)).dot (x (σ₁ 2)) + (x (σ₁ 1)).dot (x (σ₁ 3)) ≤
      (x (σ₁ 0)).dot (x (σ₁ 2)) + (x (σ₁ 0)).dot (x (σ₁ 3)) := by
    by_cases hc :
        (x (σ₀ 1)).dot (x (σ₀ 2)) + (x (σ₀ 1)).dot (x (σ₀ 3)) ≤
        (x (σ₀ 0)).dot (x (σ₀ 2)) + (x (σ₀ 0)).dot (x (σ₀ 3))
    · simpa [σ₁, ite_eq_left hc] using hc
    · have hgt : (x (σ₀ 0)).dot (x (σ₀ 2)) + (x (σ₀ 0)).dot (x (σ₀ 3)) ≤
          (x (σ₀ 1)).dot (x (σ₀ 2)) + (x (σ₀ 1)).dot (x (σ₀ 3)) := le_of_not_ge hc
      have h2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
      have h3 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
      simpa [σ₁, ite_eq_right hc, Equiv.trans_apply, h2, h3] using hgt
  -- Step 3: optionally swap 2 ↔ 3 to enforce `(dot 0 2)^2 ≤ (dot 0 3)^2`
  let σ₂ : Equiv.Perm (Fin 4) :=
    if ((x (σ₁ 0)).dot (x (σ₁ 2))) ^ 2 ≤ ((x (σ₁ 0)).dot (x (σ₁ 3))) ^ 2
    then σ₁
    else (Equiv.swap 2 3).trans σ₁
  refine ⟨σ₂, ?_⟩
  by_cases hd : ((x (σ₁ 0)).dot (x (σ₁ 2))) ^ 2 ≤ ((x (σ₁ 0)).dot (x (σ₁ 3))) ^ 2
  · simp only [Sym5, Function.comp_apply, σ₂, ite_eq_left hd]
    exact ⟨hmin₁ 0 2 (by decide), hmin₁ 0 3 (by decide), hmin₁ 1 2 (by decide),
      hmin₁ 1 3 (by decide), hmin₁ 2 3 (by decide), hsum₁, hd⟩
  · have h0 : (Equiv.swap (2 : Fin 4) 3) 0 = 0 := by decide
    have h1 : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
    have h2 : (Equiv.swap (2 : Fin 4) 3) 2 = 3 := by decide
    have h3 : (Equiv.swap (2 : Fin 4) 3) 3 = 2 := by decide
    simp only [Sym5, Function.comp_apply, σ₂, ite_eq_right hd, Equiv.trans_apply, h0, h1, h2, h3]
    refine ⟨hmin₁ 0 3 (by decide), hmin₁ 0 2 (by decide), hmin₁ 1 3 (by decide),
      hmin₁ 1 2 (by decide), ?_, by linarith only [hsum₁], le_of_not_ge hd⟩
    rw [vdot_comm (x (σ₁ 3)) (x (σ₁ 2))]
    exact hmin₁ 2 3 (by decide)

/-- Use an arbitrary unit pole. Align the horizontal projection of point 2 with the
positive x axis and choose the sign of the y axis using point 3. -/
theorem exists_polar_frame (y : Fin 4 → Vec3) (hyu : ∀ i, (y i).normSq = 1)
    (b3 : Vec3) (hb3 : b3.normSq = 1) :
    ∃ Y : Fin 4 → Vec3, (∀ i j, (Y i).dot (Y j) = (y i).dot (y j)) ∧
      (∀ i, (Y i).normSq = 1) ∧ (∀ i, (Y i).z = (y i).dot b3) ∧
      (Y 2).y = 0 ∧ 0 ≤ (Y 2).x ∧ 0 ≤ (Y 3).y := by
  let c2 : ℝ := (y 2).dot b3
  let p : Vec3 := ⟨(y 2).x - c2 * b3.x, (y 2).y - c2 * b3.y, (y 2).z - c2 * b3.z⟩
  have hp_orth : p.dot b3 = 0 := by
    have h1 : b3.x ^ 2 + b3.y ^ 2 + b3.z ^ 2 = 1 := hb3
    have hid : p.dot b3 = c2 * (1 - (b3.x ^ 2 + b3.y ^ 2 + b3.z ^ 2)) := by
      simp only [p, c2, Vec3.dot]; ring
    rw [hid, h1]; ring
  have hp_normSq : p.normSq = 1 - c2 ^ 2 := by
    have h0 : b3.x ^ 2 + b3.y ^ 2 + b3.z ^ 2 = 1 := hb3
    have h2 : (y 2).x ^ 2 + (y 2).y ^ 2 + (y 2).z ^ 2 = 1 := hyu 2
    have hid : p.normSq = ((y 2).x ^ 2 + (y 2).y ^ 2 + (y 2).z ^ 2) - 2 * c2 ^ 2 +
        c2 ^ 2 * (b3.x ^ 2 + b3.y ^ 2 + b3.z ^ 2) := by
      simp only [p, c2, Vec3.normSq, Vec3.dot]; ring
    rw [hid, h0, h2]; ring
  have hex_b1 : ∃ b1 : Vec3, b1.normSq = 1 ∧ b1.dot b3 = 0 ∧
      0 ≤ (y 2).dot b1 ∧ (y 2).dot b1 ^ 2 = 1 - c2 ^ 2 := by
    by_cases hp0 : p.normSq = 0
    · obtain ⟨b1, hb1u, hb1o⟩ := exists_unit_orth b3
      have hp0' : p.x ^ 2 + p.y ^ 2 + p.z ^ 2 = 0 := hp0
      have hpx : p.x = 0 := by nlinarith only [hp0', sq_nonneg p.y, sq_nonneg p.z]
      have hpy : p.y = 0 := by nlinarith only [hp0', sq_nonneg p.x, sq_nonneg p.z]
      have hpz : p.z = 0 := by nlinarith only [hp0', sq_nonneg p.x, sq_nonneg p.y]
      have hy2b1 : (y 2).dot b1 = 0 := by
        have hdot0 : p.dot b1 = 0 := by simp [Vec3.dot, hpx, hpy, hpz]
        have hrel : p.dot b1 = (y 2).dot b1 - c2 * b3.dot b1 := by
          simp only [p, Vec3.dot]; ring
        rw [hb1o, mul_zero, sub_zero] at hrel
        linarith only [hdot0, hrel]
      refine ⟨b1, hb1u, by rw [vdot_comm]; exact hb1o, by linarith only [hy2b1], ?_⟩
      rw [hy2b1]
      linarith only [hp0, hp_normSq]
    · have hppos : 0 < p.normSq := lt_of_le_of_ne (by unfold Vec3.normSq; positivity) (Ne.symm hp0)
      let r := Real.sqrt p.normSq
      have hr : 0 < r := Real.sqrt_pos.2 hppos
      have hr2 : r ^ 2 = p.normSq := Real.sq_sqrt hppos.le
      let b1 : Vec3 := ⟨p.x / r, p.y / r, p.z / r⟩
      have hb1u : b1.normSq = 1 := by
        simp only [b1, Vec3.normSq]
        field_simp [hr.ne']
        simpa [Vec3.normSq] using hr2.symm
      have hb1o : b1.dot b3 = 0 := by
        have h : b1.dot b3 = p.dot b3 / r := by simp only [b1, Vec3.dot]; ring
        rw [h, hp_orth, zero_div]
      have hy2b1 : (y 2).dot b1 = r := by
        have hpdot : p.dot (y 2) = p.normSq := by
          have h : p.dot (y 2) = p.normSq + c2 * p.dot b3 := by
            simp only [p, Vec3.dot, Vec3.normSq]; ring
          rw [h, hp_orth, mul_zero, add_zero]
        have h : (y 2).dot b1 = p.dot (y 2) / r := by simp only [b1, Vec3.dot]; ring
        rw [h, hpdot, ← hr2]
        field_simp [hr.ne']
      refine ⟨b1, hb1u, hb1o, hy2b1.symm ▸ hr.le, ?_⟩
      rw [hy2b1, hr2, hp_normSq]
  obtain ⟨b1, hb1, hb13, hy2b1_nn, hy2b1_sq⟩ := hex_b1
  let b2₀ : Vec3 := b3.cross b1
  have hb2₀ : b2₀.normSq = 1 := by
    have hc := cross_normSq b3 b1
    rw [hb3, hb1, vdot_comm b3 b1, hb13] at hc
    simpa [b2₀] using hc
  have hb2₀_1 : b1.dot b2₀ = 0 := by
    simp only [b2₀, Vec3.dot, Vec3.cross]; ring
  have hb2₀_3 : b2₀.dot b3 = 0 := by
    simp only [b2₀, Vec3.dot, Vec3.cross]; ring
  let b2 : Vec3 := if 0 ≤ (y 3).dot b2₀ then b2₀ else -b2₀
  have hb2 : b2.normSq = 1 := by
    by_cases h : 0 ≤ (y 3).dot b2₀ <;> simp [b2, h, normSq_neg, hb2₀]
  have hb12 : b1.dot b2 = 0 := by
    by_cases h : 0 ≤ (y 3).dot b2₀
    · simpa [b2, h] using hb2₀_1
    · simp only [b2, ite_eq_right h, vdot_comm b1 (-b2₀), dot_neg_left,
        vdot_comm b2₀ b1, hb2₀_1, neg_zero]
  have hb23 : b2.dot b3 = 0 := by
    by_cases h : 0 ≤ (y 3).dot b2₀
    · simpa [b2, h] using hb2₀_3
    · simp only [b2, ite_eq_right h, dot_neg_left, hb2₀_3, neg_zero]
  have hy3b2_nn : 0 ≤ (y 3).dot b2 := by
    by_cases h : 0 ≤ (y 3).dot b2₀
    · simp [b2, h]
    · simp only [b2, ite_eq_right h, vdot_comm (y 3) (-b2₀), dot_neg_left, vdot_comm b2₀ (y 3)]
      linarith only [le_of_not_ge h]
  -- Coordinates of y i in the orthonormal frame (b1, b2, b3):
  let Y : Fin 4 → Vec3 := fun i => ⟨(y i).dot b1, (y i).dot b2, (y i).dot b3⟩
  have hYdot (i j : Fin 4) : (Y i).dot (Y j) = (y i).dot (y j) := by
    dsimp [Y, Vec3.dot]
    exact orthonormal_parseval hb1 hb2 hb3 hb12 hb13 hb23 (y i) (y j)
  have hYnorm (i : Fin 4) : (Y i).normSq = 1 := by
    have h := hYdot i i
    have hyi : (y i).dot (y i) = 1 := by simpa [Vec3.dot, Vec3.normSq, pow_two] using hyu i
    simpa [Vec3.normSq, Vec3.dot, pow_two] using h.trans hyi
  have hY2_y : (Y 2).y = 0 := by
    have hn : (Y 2).x ^ 2 + (Y 2).y ^ 2 + (Y 2).z ^ 2 = 1 := hYnorm 2
    have hx2 : (Y 2).x ^ 2 = 1 - (Y 2).z ^ 2 := by
      simpa [Y, c2] using hy2b1_sq
    nlinarith only [hn, hx2, sq_nonneg (Y 2).y]
  exact ⟨Y, hYdot, hYnorm, fun _ => rfl, hY2_y, hy2b1_nn, hy3b2_nn⟩

/-- Every unit-sphere four-point configuration is equivalent (up to `O(3) × S_4`) to a point
in either `InDomain5S` or `InDomain5N`. -/
theorem exists_chart5_equiv (x : Fin 4 → Vec3) (hu : ∀ i, (x i).normSq = 1) :
    ∃ (σ : Equiv.Perm (Fin 4)) (u1 v1 t2 u3 v3 : ℝ),
      (InDomain5S u1 v1 t2 u3 v3 ∧
        ∀ i j, (x (σ i)).dot (x (σ j)) =
          (chart5S u1 v1 t2 u3 v3 i).dot (chart5S u1 v1 t2 u3 v3 j)) ∨
      (InDomain5N u1 v1 t2 u3 v3 ∧
        ∀ i j, (x (σ i)).dot (x (σ j)) =
          (chart5N u1 v1 t2 u3 v3 i).dot (chart5N u1 v1 t2 u3 v3 j)) := by
  obtain ⟨σ, hsym⟩ := exists_perm_sym5 x
  let y : Fin 4 → Vec3 := x ∘ σ
  have hyu (i : Fin 4) : (y i).normSq = 1 := hu (σ i)
  obtain ⟨Y, hYdot, hYnorm, hYz, hY2_y, hy2b1_nn, hy3b2_nn⟩ :=
    exists_polar_frame y hyu (y 0) (hyu 0)
  have hY0 : Y 0 = ⟨0, 0, 1⟩ := by
    have hz : (Y 0).z = 1 := by
      rw [hYz]
      simpa [Vec3.dot, Vec3.normSq, pow_two] using hyu 0
    have hn : (Y 0).x ^ 2 + (Y 0).y ^ 2 + (Y 0).z ^ 2 = 1 := hYnorm 0
    have hx : (Y 0).x = 0 := by rw [hz] at hn; nlinarith [sq_nonneg (Y 0).y]
    have hy : (Y 0).y = 0 := by rw [hz] at hn; nlinarith [sq_nonneg (Y 0).x]
    exact (show Y 0 = ⟨(Y 0).x, (Y 0).y, (Y 0).z⟩ from rfl).trans (by rw [hx, hy, hz])
  -- Stereographic coordinates for Y 2 and Y 3:
  let x2 := (Y 2).x; let z2 := (Y 2).z
  have hx2_nn : 0 ≤ x2 := hy2b1_nn
  have h2_sq : x2 ^ 2 + z2 ^ 2 = 1 := by
    have hn : x2 ^ 2 + (Y 2).y ^ 2 + z2 ^ 2 = 1 := hYnorm 2
    rw [hY2_y] at hn; linarith only [hn]
  let t2 : ℝ := z2 / (1 + x2)
  have hd2_pos : 0 < 1 + x2 := by linarith only [hx2_nn]
  have ht2_sq : t2 ^ 2 ≤ 1 := by
    dsimp [t2]
    rw [div_pow, div_le_one (by positivity)]
    nlinarith only [h2_sq, hx2_nn]
  have ht2_lo : -1 ≤ t2 := by nlinarith only [ht2_sq]
  have ht2_hi : t2 ≤ 1 := by nlinarith only [ht2_sq]
  have hY2_eq : Y 2 = ⟨(1 - t2 ^ 2) / (1 + t2 ^ 2), 0, 2 * t2 / (1 + t2 ^ 2)⟩ := by
    cases hY2 : Y 2 with
    | mk ax ay az =>
      have hay : ay = 0 := by simpa [hY2] using hY2_y
      have hax : ax = x2 := by simp [x2, hY2]
      have haz : az = z2 := by simp [z2, hY2]
      rw [hay, hax, haz]
      congr 1
      · dsimp [t2]; field_simp [hd2_pos.ne']; linear_combination (1 + x2) * h2_sq
      · dsimp [t2]; field_simp [hd2_pos.ne']; linear_combination z2 * h2_sq
  let x3 := (Y 3).x; let y3 := (Y 3).y; let z3 := (Y 3).z
  have hy3_nn : 0 ≤ y3 := hy3b2_nn
  have h3_sq : x3 ^ 2 + y3 ^ 2 + z3 ^ 2 = 1 := hYnorm 3
  let u3 : ℝ := x3 / (1 + y3)
  let v3 : ℝ := z3 / (1 + y3)
  have hd3_pos : 0 < 1 + y3 := by linarith only [hy3_nn]
  have huv3_le : u3 ^ 2 + v3 ^ 2 ≤ 1 := by
    dsimp [u3, v3]
    rw [div_pow, div_pow, ← add_div, div_le_one (by positivity)]
    nlinarith only [h3_sq, hy3_nn]
  have hY3_eq : Y 3 = ⟨2 * u3 / (1 + u3 ^ 2 + v3 ^ 2),
      (1 - u3 ^ 2 - v3 ^ 2) / (1 + u3 ^ 2 + v3 ^ 2),
      2 * v3 / (1 + u3 ^ 2 + v3 ^ 2)⟩ := by
    cases hY3 : Y 3 with
    | mk ax ay az =>
      have hax : ax = x3 := by simp [x3, hY3]
      have hay : ay = y3 := by simp [y3, hY3]
      have haz : az = z3 := by simp [z3, hY3]
      rw [hax, hay, haz]
      congr 1
      · dsimp [u3, v3]; field_simp [hd3_pos.ne']; linear_combination x3 * h3_sq
      · dsimp [u3, v3]; field_simp [hd3_pos.ne']; linear_combination (1 + y3) * h3_sq
      · dsimp [u3, v3]; field_simp [hd3_pos.ne']; linear_combination z3 * h3_sq
  -- Case split on z1 = (Y 1).z ≤ 0 (Chart S) vs > 0 (Chart N):
  let x1 := (Y 1).x; let y1 := (Y 1).y; let z1 := (Y 1).z
  have h1_sq : x1 ^ 2 + y1 ^ 2 + z1 ^ 2 = 1 := hYnorm 1
  by_cases hz1 : z1 ≤ 0
  · let u1 : ℝ := x1 / (1 - z1)
    let v1 : ℝ := y1 / (1 - z1)
    have hd1_pos : 0 < 1 - z1 := by linarith only [hz1]
    have huv1_le : u1 ^ 2 + v1 ^ 2 ≤ 1 := by
      dsimp [u1, v1]
      rw [div_pow, div_pow, ← add_div, div_le_one (by positivity)]
      nlinarith only [h1_sq, hz1]
    have hY1_eq : Y 1 = ⟨2 * u1 / (1 + u1 ^ 2 + v1 ^ 2),
        2 * v1 / (1 + u1 ^ 2 + v1 ^ 2),
        (u1 ^ 2 + v1 ^ 2 - 1) / (1 + u1 ^ 2 + v1 ^ 2)⟩ := by
      cases hY1 : Y 1 with
      | mk ax ay az =>
        have hax : ax = x1 := by simp [x1, hY1]
        have hay : ay = y1 := by simp [y1, hY1]
        have haz : az = z1 := by simp [z1, hY1]
        rw [hax, hay, haz]
        congr 1
        · dsimp [u1, v1]; field_simp [hd1_pos.ne']; linear_combination x1 * h1_sq
        · dsimp [u1, v1]; field_simp [hd1_pos.ne']; linear_combination y1 * h1_sq
        · dsimp [u1, v1]; field_simp [hd1_pos.ne']; linear_combination (z1 - 1) * h1_sq
    have hY_eq : ∀ i, Y i = chart5S u1 v1 t2 u3 v3 i := by
      intro i
      fin_cases i
      · exact hY0
      · exact hY1_eq
      · exact hY2_eq
      · exact hY3_eq
    have hdots : ∀ i j, (x (σ i)).dot (x (σ j)) =
        (chart5S u1 v1 t2 u3 v3 i).dot (chart5S u1 v1 t2 u3 v3 j) := by
      intro i j
      rw [← hY_eq i, ← hY_eq j, hYdot i j]; rfl
    refine ⟨σ, u1, v1, t2, u3, v3, Or.inl ⟨⟨huv1_le, ht2_lo, ht2_hi, huv3_le, ?_⟩, hdots⟩⟩
    exact sym5_of_dot_eq hdots hsym
  · have hz1_pos : 0 < z1 := lt_of_not_ge hz1
    let u1 : ℝ := x1 / (1 + z1)
    let v1 : ℝ := y1 / (1 + z1)
    have hd1_pos : 0 < 1 + z1 := by linarith only [hz1_pos]
    have huv1_le : u1 ^ 2 + v1 ^ 2 ≤ 1 := by
      dsimp [u1, v1]
      rw [div_pow, div_pow, ← add_div, div_le_one (by positivity)]
      nlinarith only [h1_sq, hz1_pos]
    have hY1_eq : Y 1 = ⟨2 * u1 / (1 + u1 ^ 2 + v1 ^ 2),
        2 * v1 / (1 + u1 ^ 2 + v1 ^ 2),
        (1 - u1 ^ 2 - v1 ^ 2) / (1 + u1 ^ 2 + v1 ^ 2)⟩ := by
      cases hY1 : Y 1 with
      | mk ax ay az =>
        have hax : ax = x1 := by simp [x1, hY1]
        have hay : ay = y1 := by simp [y1, hY1]
        have haz : az = z1 := by simp [z1, hY1]
        rw [hax, hay, haz]
        congr 1
        · dsimp [u1, v1]; field_simp [hd1_pos.ne']; linear_combination x1 * h1_sq
        · dsimp [u1, v1]; field_simp [hd1_pos.ne']; linear_combination y1 * h1_sq
        · dsimp [u1, v1]; field_simp [hd1_pos.ne']; linear_combination (1 + z1) * h1_sq
    have hY_eq : ∀ i, Y i = chart5N u1 v1 t2 u3 v3 i := by
      intro i
      fin_cases i
      · exact hY0
      · exact hY1_eq
      · exact hY2_eq
      · exact hY3_eq
    have hdots : ∀ i j, (x (σ i)).dot (x (σ j)) =
        (chart5N u1 v1 t2 u3 v3 i).dot (chart5N u1 v1 t2 u3 v3 j) := by
      intro i j
      rw [← hY_eq i, ← hY_eq j, hYdot i j]; rfl
    -- From Sym5: z2 = Y 0 . Y 2 ≥ Y 0 . Y 1 = z1 > 0 and z3 = Y 0 . Y 3 ≥ z1 > 0!
    have hsymY : Sym5 Y := sym5_of_dot_eq (fun i j => (hYdot i j).symm) hsym
    have hdot01 : (Y 0).dot (Y 1) = z1 := by simp [hY0, Vec3.dot, z1]
    have hdot02 : (Y 0).dot (Y 2) = z2 := by simp [hY0, Vec3.dot, z2]
    have hdot03 : (Y 0).dot (Y 3) = z3 := by simp [hY0, Vec3.dot, z3]
    have hz2_nn : 0 ≤ z2 := by linarith only [hz1_pos, hdot01, hdot02, hsymY.1]
    have hz3_nn : 0 ≤ z3 := by linarith only [hz1_pos, hdot01, hdot03, hsymY.2.1]
    have ht2_nn : 0 ≤ t2 := div_nonneg hz2_nn hd2_pos.le
    have hv3_nn : 0 ≤ v3 := div_nonneg hz3_nn hd3_pos.le
    refine ⟨σ, u1, v1, t2, u3, v3, Or.inr ⟨⟨huv1_le, ht2_nn, ht2_hi, huv3_le, hv3_nn, ?_⟩, hdots⟩⟩
    exact sym5_of_dot_eq hdots hsym

/-- At `(0, 0, 0, 0, 0)` (representative of `T_1`), off-diagonal dots lie in `{0, -1}`. -/
theorem chart5S_zero_dots (i j : Fin 4) (hij : i ≠ j) :
    (chart5S 0 0 0 0 0 i).dot (chart5S 0 0 0 0 0 j) = 0 ∨
    (chart5S 0 0 0 0 0 i).dot (chart5S 0 0 0 0 0 j) = -1 := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact (hij rfl).elim
    | norm_num [chart5S, Vec3.dot]

/-- At `(0, 0, 0, -1, 0)` (representative of `T_0`), off-diagonal dots lie in `{0, -1}`. -/
theorem chart5S_T0_dots (i j : Fin 4) (hij : i ≠ j) :
    (chart5S 0 0 0 (-1) 0 i).dot (chart5S 0 0 0 (-1) 0 j) = 0 ∨
    (chart5S 0 0 0 (-1) 0 i).dot (chart5S 0 0 0 (-1) 0 j) = -1 := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact (hij rfl).elim
    | norm_num [chart5S, Vec3.dot]

/-- No four unit vectors in `ℝ³` can be mutually orthogonal. -/
private lemma not_four_orthonormal {a b c d : Vec3}
    (ha : a.normSq = 1) (hb : b.normSq = 1) (hc : c.normSq = 1) (hd : d.normSq = 1)
    (hab : a.dot b = 0) (hac : a.dot c = 0) (hbc : b.dot c = 0)
    (had : a.dot d = 0) (hbd : b.dot d = 0) (hcd : c.dot d = 0) : False := by
  have hp := orthonormal_parseval ha hb hc hab hac hbc d d
  have hda : d.dot a = 0 := by rw [vdot_comm]; exact had
  have hdb : d.dot b = 0 := by rw [vdot_comm]; exact hbd
  have hdc : d.dot c = 0 := by rw [vdot_comm]; exact hcd
  have hdd : d.dot d = 1 := by simpa [Vec3.dot, Vec3.normSq, pow_two] using hd
  rw [hda, hdb, hdc, hdd] at hp
  norm_num at hp

/-- Two unit vectors with dot product `-1` are negatives of each other. -/
private lemma eq_neg_of_dot_neg_one {u v : Vec3}
    (hu : u.normSq = 1) (hv : v.normSq = 1) (h : u.dot v = -1) : v = -u := by
  simp only [Vec3.normSq, Vec3.dot] at hu hv h
  have hsum : (v.x + u.x) ^ 2 + (v.y + u.y) ^ 2 + (v.z + u.z) ^ 2 = 0 := by
    nlinarith only [hu, hv, h]
  have hx : v.x = -u.x := by nlinarith only [hsum, sq_nonneg (v.y + u.y), sq_nonneg (v.z + u.z)]
  have hy : v.y = -u.y := by nlinarith only [hsum, sq_nonneg (v.x + u.x), sq_nonneg (v.z + u.z)]
  have hz : v.z = -u.z := by nlinarith only [hsum, sq_nonneg (v.x + u.x), sq_nonneg (v.y + u.y)]
  cases v with
  | mk vx vy vz =>
    change vx = -u.x at hx
    change vy = -u.y at hy
    change vz = -u.z at hz
    rw [hx, hy, hz]; rfl

/-- Equality rigidity: six unit vectors on `S^2` whose off-diagonal pairwise dot products
all lie in `{0, -1}` must form a regular octahedron. -/
theorem isOctahedron_of_dots_zero_or_neg_one (x : Fin 6 → Vec3)
    (hu : ∀ i, (x i).normSq = 1)
    (hdot : ∀ i j : Fin 6, i ≠ j → (x i).dot (x j) = 0 ∨ (x i).dot (x j) = -1) :
    IsOctahedron x := by
  -- Every vertex has at most one antipodal partner.
  have hant_uniq : ∀ {i j k : Fin 6},
      (x i).dot (x j) = -1 → (x i).dot (x k) = -1 → j = k := by
    intro i j k hij hik
    by_contra hjk
    have hj : x j = -x i := eq_neg_of_dot_neg_one (hu i) (hu j) hij
    have hk : x k = -x i := eq_neg_of_dot_neg_one (hu i) (hu k) hik
    have h1 : (x j).dot (x k) = 1 := by
      rw [hj, hk, dot_neg_left, vdot_comm (x i) (-x i), dot_neg_left, neg_neg]
      simpa [Vec3.dot, Vec3.normSq, pow_two] using hu i
    rcases hdot j k hjk with h0 | hm1
    · linarith only [h1, h0]
    · linarith only [h1, hm1]
  -- Helper: any subset S ⊆ Fin 6 of size ≥ 4 contains an antipodal pair.
  have hex_ant : ∀ (S : Finset (Fin 6)), 4 ≤ S.card →
      ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ (x i).dot (x j) = -1 := by
    intro S hcard
    by_contra hall
    push Not at hall
    have horth (i j : Fin 6) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) : (x i).dot (x j) = 0 :=
      (hdot i j hij).resolve_right (hall i hi j hj hij)
    -- Extract 4 distinct elements from S
    obtain ⟨i0, hi0, hS1⟩ : ∃ a ∈ S, 3 ≤ (S.erase a).card := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      exact ⟨a, ha, by rw [Finset.card_erase_of_mem ha]; omega⟩
    obtain ⟨i1, hi1', hS2⟩ : ∃ a ∈ S.erase i0, 2 ≤ ((S.erase i0).erase a).card := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase i0).card)
      exact ⟨a, ha, by rw [Finset.card_erase_of_mem ha]; omega⟩
    obtain ⟨i2, hi2', hS3⟩ : ∃ a ∈ (S.erase i0).erase i1,
        1 ≤ (((S.erase i0).erase i1).erase a).card := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase i0).erase i1).card)
      exact ⟨a, ha, by rw [Finset.card_erase_of_mem ha]; omega⟩
    obtain ⟨i3, hi3'⟩ := Finset.card_pos.mp (by omega : 0 < (((S.erase i0).erase i1).erase i2).card)
    have h10 : i1 ≠ i0 := (Finset.mem_erase.mp hi1').1
    have hi1 : i1 ∈ S := (Finset.mem_erase.mp hi1').2
    have h21 : i2 ≠ i1 := (Finset.mem_erase.mp hi2').1
    have h20 : i2 ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi2').2).1
    have hi2 : i2 ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hi2').2).2
    have h32 : i3 ≠ i2 := (Finset.mem_erase.mp hi3').1
    have h31 : i3 ≠ i1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi3').2).1
    have h30 : i3 ≠ i0 :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi3').2).2).1
    have hi3 : i3 ∈ S :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi3').2).2).2
    exact not_four_orthonormal (hu i0) (hu i1) (hu i2) (hu i3)
      (horth i0 i1 hi0 hi1 h10.symm) (horth i0 i2 hi0 hi2 h20.symm)
      (horth i1 i2 hi1 hi2 h21.symm) (horth i0 i3 hi0 hi3 h30.symm)
      (horth i1 i3 hi1 hi3 h31.symm) (horth i2 i3 hi2 hi3 h32.symm)
  -- Pair 1: (a, a') from Finset.univ (card 6 ≥ 4)
  obtain ⟨a, _, a', _, haa', hdot_a⟩ := hex_ant Finset.univ (by decide)
  let S1 : Finset (Fin 6) := (Finset.univ.erase a).erase a'
  have hS1_card : S1.card = 4 := by
    have ha'_in : a' ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨haa'.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem ha'_in, Finset.card_erase_of_mem (Finset.mem_univ a)]
    decide
  -- Pair 2: (b, b') from S1 (card 4 ≥ 4)
  obtain ⟨b, hb1, b', hb'1, hbb', hdot_b⟩ := hex_ant S1 (by omega)
  let S2 : Finset (Fin 6) := (S1.erase b).erase b'
  have hS2_card : S2.card = 2 := by
    have hb'_in : b' ∈ S1.erase b := Finset.mem_erase.mpr ⟨hbb'.symm, hb'1⟩
    rw [Finset.card_erase_of_mem hb'_in, Finset.card_erase_of_mem hb1, hS1_card]
  obtain ⟨c, hc2, c', hc'2, hcc'⟩ : ∃ c ∈ S2, ∃ c' ∈ S2, c ≠ c' := by
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < S2.card)
    have hcard' : (S2.erase c).card = 1 := by rw [Finset.card_erase_of_mem hc, hS2_card]
    obtain ⟨c', hc'⟩ := Finset.card_pos.mp (by omega : 0 < (S2.erase c).card)
    exact ⟨c, hc, c', (Finset.mem_erase.mp hc').2, (Finset.mem_erase.mp hc').1.symm⟩
  -- Unpack distinctness of all 6 indices a, a', b, b', c, c'
  have hba' : b ≠ a' := (Finset.mem_erase.mp hb1).1
  have hba : b ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hb1).2).1
  have hb'a' : b' ≠ a' := (Finset.mem_erase.mp hb'1).1
  have hb'a : b' ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hb'1).2).1
  have hcb' : c ≠ b' := (Finset.mem_erase.mp hc2).1
  have hc1 : c ∈ S1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc2).2).2
  have hcb : c ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hc2).2).1
  have hca' : c ≠ a' := (Finset.mem_erase.mp hc1).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc1).2).1
  have hc'b' : c' ≠ b' := (Finset.mem_erase.mp hc'2).1
  have hc'1 : c' ∈ S1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc'2).2).2
  have hc'b : c' ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hc'2).2).1
  have hc'a' : c' ≠ a' := (Finset.mem_erase.mp hc'1).1
  have hc'a : c' ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc'1).2).1
  -- Mutual orthogonality of x a, x b, x c, and x c' to x a, x b:
  have hab : (x a).dot (x b) = 0 :=
    (hdot a b hba.symm).resolve_right (fun h => hba' (hant_uniq hdot_a h).symm)
  have hac : (x a).dot (x c) = 0 :=
    (hdot a c hca.symm).resolve_right (fun h => hca' (hant_uniq hdot_a h).symm)
  have hac' : (x a).dot (x c') = 0 :=
    (hdot a c' hc'a.symm).resolve_right (fun h => hc'a' (hant_uniq hdot_a h).symm)
  have hbc : (x b).dot (x c) = 0 :=
    (hdot b c hcb.symm).resolve_right (fun h => hcb' (hant_uniq hdot_b h).symm)
  have hbc' : (x b).dot (x c') = 0 :=
    (hdot b c' hc'b.symm).resolve_right (fun h => hc'b' (hant_uniq hdot_b h).symm)
  -- Therefore x c and x c' cannot be orthogonal (else 4 mutually orthogonal unit vectors!),
  -- so (x c).dot (x c') = -1!
  have hdot_c : (x c).dot (x c') = -1 :=
    (hdot c c' hcc').resolve_left (fun h0 =>
      not_four_orthonormal (hu a) (hu b) (hu c) (hu c') hab hac hbc hac' hbc' h0)
  -- Build the permutation σ : Fin 6 ≃ Fin 6 sending ![a, a', b, b', c, c']
  let f : Fin 6 → Fin 6 := ![a, a', b, b', c, c']
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [f, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val, Fin.isValue] at hij
    all_goals first
      | rfl
      | exact (haa' hij).elim | exact (haa' hij.symm).elim
      | exact (hba hij.symm).elim | exact (hba hij).elim
      | exact (hb'a hij.symm).elim | exact (hb'a hij).elim
      | exact (hca hij.symm).elim | exact (hca hij).elim
      | exact (hc'a hij.symm).elim | exact (hc'a hij).elim
      | exact (hba' hij.symm).elim | exact (hba' hij).elim
      | exact (hb'a' hij.symm).elim | exact (hb'a' hij).elim
      | exact (hca' hij.symm).elim | exact (hca' hij).elim
      | exact (hc'a' hij.symm).elim | exact (hc'a' hij).elim
      | exact (hbb' hij).elim | exact (hbb' hij.symm).elim
      | exact (hcb hij.symm).elim | exact (hcb hij).elim
      | exact (hc'b hij.symm).elim | exact (hc'b hij).elim
      | exact (hcb' hij.symm).elim | exact (hcb' hij).elim
      | exact (hc'b' hij.symm).elim | exact (hc'b' hij).elim
      | exact (hcc' hij).elim | exact (hcc' hij.symm).elim
  let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨x a, x b, x c, σ, hu a, hu b, hu c, hab, hac, hbc, ?_⟩
  intro i
  fin_cases i
  · rfl
  · exact eq_neg_of_dot_neg_one (hu a) (hu a') hdot_a
  · rfl
  · exact eq_neg_of_dot_neg_one (hu b) (hu b') hdot_b
  · rfl
  · exact eq_neg_of_dot_neg_one (hu c) (hu c') hdot_c

end Protect4
