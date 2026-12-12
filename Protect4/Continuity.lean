import Protect4.GramScore
import Protect4.ScoreBounds
import Protect4.Relabeling

/-! The normalized tetrahedron score is continuous on the unit sphere,
including at configurations with zero surface area. -/

namespace Protect4

open Filter Topology

/-- A unit point with the topology inherited from Euclidean three-space. -/
abbrev UnitSpherePoint := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- Forget the topology and retain the three Cartesian coordinates. -/
def sphereVec (u : UnitSpherePoint) : Vec3 :=
  ⟨u.val.ofLp 0, u.val.ofLp 1, u.val.ofLp 2⟩

theorem sphereVec_normSq (u : UnitSpherePoint) : (sphereVec u).normSq = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq u.val
  rw [mem_sphere_zero_iff_norm.mp u.property] at h
  simpa [sphereVec, Vec3.normSq, Fin.sum_univ_three, add_assoc] using h.symm

instance unitSpherePointCompactSpace : CompactSpace UnitSpherePoint :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

@[fun_prop] private theorem continuous_sphereVec_x :
    Continuous fun u : UnitSpherePoint => (sphereVec u).x :=
  (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp continuous_subtype_val

@[fun_prop] private theorem continuous_sphereVec_y :
    Continuous fun u : UnitSpherePoint => (sphereVec u).y :=
  (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_subtype_val

@[fun_prop] private theorem continuous_sphereVec_z :
    Continuous fun u : UnitSpherePoint => (sphereVec u).z :=
  (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_subtype_val

private noncomputable def rawTerm (x : Fin 4 → Vec3) (i j k l : Fin 4) : ℝ :=
  tetScore (x i) (x j) (x k) (x l)

private def applyTetraTerm (F : Vec3 → Vec3 → Vec3 → Vec3 → ℝ)
    (x : Fin 4 → Vec3) (i j k l : Fin 4) : ℝ :=
  F (x i) (x j) (x k) (x l)

/-- Invariance under adjacent exchanges suffices for invariance under
all relabelings of a tetrahedron. -/
theorem tetraExpression_perm (F : Vec3 → Vec3 → Vec3 → Vec3 → ℝ)
    (h₁ : ∀ a b c d, F b a c d = F a b c d)
    (h₂ : ∀ a b c d, F a c b d = F a b c d)
    (h₃ : ∀ a b c d, F a b d c = F a b c d)
    (x : Fin 4 → Vec3) (σ : Equiv.Perm (Fin 4)) :
    F (x (σ 0)) (x (σ 1)) (x (σ 2)) (x (σ 3)) = F (x 0) (x 1) (x 2) (x 3) := by
  classical
  have sort₁ (y : Fin 4 → Vec3) (i j k l : Fin 4) (_h : j < i) :
      applyTetraTerm F y i j k l = applyTetraTerm F y j i k l :=
    h₁ (y j) (y i) (y k) (y l)
  have sort₂ (y : Fin 4 → Vec3) (i j k l : Fin 4) (_h : k < j) :
      applyTetraTerm F y i j k l = applyTetraTerm F y i k j l :=
    h₂ (y i) (y k) (y j) (y l)
  have sort₃ (y : Fin 4 → Vec3) (i j k l : Fin 4) (_h : l < k) :
      applyTetraTerm F y i j k l = applyTetraTerm F y i j l k :=
    h₃ (y i) (y j) (y l) (y k)
  have hswap (y : Fin 4 → Vec3) (i j : Fin 4) :
      applyTetraTerm F (y ∘ Equiv.swap i j) 0 1 2 3 = applyTetraTerm F y 0 1 2 3 := by
    fin_cases i <;> fin_cases j
    all_goals
      norm_num [applyTetraTerm, Function.comp_apply, Equiv.swap_apply_def]
    all_goals
      change applyTetraTerm F y _ _ _ _ = applyTetraTerm F y 0 1 2 3
      repeat simp (disch := decide) only [sort₁, sort₂, sort₃]
    all_goals exact sort₁ y 1 0 2 3 (by decide)
  change applyTetraTerm F (x ∘ σ) 0 1 2 3 = applyTetraTerm F x 0 1 2 3
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => rfl
  | mul_swap σ i j _ h =>
    change applyTetraTerm F ((x ∘ σ) ∘ Equiv.swap i j) 0 1 2 3 = applyTetraTerm F x 0 1 2 3
    rw [hswap, h]

theorem exists_perm_first_pair_four (i j : Fin 4) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = i ∧ σ 1 = j := by
  let p := Equiv.swap (0 : Fin 4) i
  have hpi : p 0 = i := Equiv.swap_apply_left _ _
  have hpj : p.symm j ≠ 0 := by
    intro h
    have he := congrArg p h
    exact hij.symm (by simpa only [Equiv.apply_symm_apply, hpi] using he)
  let q := Equiv.swap (1 : Fin 4) (p.symm j)
  refine ⟨q.trans p, ?_, ?_⟩
  · change p (q 0) = i
    rw [show q 0 = 0 from Equiv.swap_apply_of_ne_of_ne (by decide) hpj.symm, hpi]
  · change p (q 1) = j
    rw [show q 1 = p.symm j from Equiv.swap_apply_left _ _, Equiv.apply_symm_apply]

@[fun_prop] private theorem continuous_cfg_x {ι : Type*} (i : ι) :
    Continuous fun x : ι → UnitSpherePoint => (sphereVec (x i)).x :=
  continuous_sphereVec_x.comp (continuous_apply i)

@[fun_prop] private theorem continuous_cfg_y {ι : Type*} (i : ι) :
    Continuous fun x : ι → UnitSpherePoint => (sphereVec (x i)).y :=
  continuous_sphereVec_y.comp (continuous_apply i)

@[fun_prop] private theorem continuous_cfg_z {ι : Type*} (i : ι) :
    Continuous fun x : ι → UnitSpherePoint => (sphereVec (x i)).z :=
  continuous_sphereVec_z.comp (continuous_apply i)

@[fun_prop] theorem continuous_sphereSqDist {ι : Type*} (i j : ι) :
    Continuous fun x : ι → UnitSpherePoint => sqDist (sphereVec (x i)) (sphereVec (x j)) := by
  simp only [sqDist, Vec3.normSq, sub_x, sub_y, sub_z]
  fun_prop

@[fun_prop] private theorem continuous_rawArea :
    Continuous fun x : Fin 4 → UnitSpherePoint =>
      tetDoubleArea (sphereVec (x 0)) (sphereVec (x 1)) (sphereVec (x 2)) (sphereVec (x 3)) := by
  simp only [tetDoubleArea, faceDoubleArea, Vec3.normSq, Vec3.cross, sub_x, sub_y, sub_z]
  fun_prop

@[fun_prop] private theorem continuous_rawVolume :
    Continuous fun x : Fin 4 → UnitSpherePoint =>
      tetDet (sphereVec (x 0)) (sphereVec (x 1)) (sphereVec (x 2)) (sphereVec (x 3)) := by
  simp only [tetDet, det3, sub_x, sub_y, sub_z]
  fun_prop

/-- The normalized score of four points in a fixed label order. -/
noncomputable def sphereTetScore (x : Fin 4 → UnitSpherePoint) : ℝ :=
  rawTerm (sphereVec ∘ x) 0 1 2 3

private lemma continuous_relabel (σ : Equiv.Perm (Fin 4)) :
    Continuous fun x : Fin 4 → UnitSpherePoint => x ∘ σ :=
  continuous_pi (fun i => continuous_apply (σ i))

theorem sphereTetScore_perm (x : Fin 4 → UnitSpherePoint) (σ : Equiv.Perm (Fin 4)) :
    sphereTetScore (x ∘ σ) = sphereTetScore x :=
  tetraExpression_perm tetScore tetScore_swap₁ tetScore_swap₂ tetScore_swap₃ (sphereVec ∘ x) σ

private lemma sphereTetScore_nonneg (x : Fin 4 → UnitSpherePoint) : 0 ≤ sphereTetScore x :=
  tetScore_nonneg _ _ _ _

private lemma sqDist_nonneg (u v : Vec3) : 0 ≤ sqDist u v :=
  normSq_nonneg _

private lemma sqDist_self (u : Vec3) : sqDist u u = 0 := by
  simp [sqDist, Vec3.normSq]

private lemma sphereTetScore_zero_of_first_sqDist_eq_zero {x : Fin 4 → UnitSpherePoint}
    (h : sqDist (sphereVec (x 0)) (sphereVec (x 1)) = 0) : sphereTetScore x = 0 := by
  let p := sphereVec (x 1) - sphereVec (x 0)
  change p.x ^ 2 + p.y ^ 2 + p.z ^ 2 = 0 at h
  have hx : p.x = 0 := by nlinarith only [h, sq_nonneg p.y, sq_nonneg p.z]
  have hy : p.y = 0 := by nlinarith only [h, sq_nonneg p.x, sq_nonneg p.z]
  have hz : p.z = 0 := by nlinarith only [h, sq_nonneg p.x, sq_nonneg p.y]
  apply tetScore_eq_zero_of_tetDet_eq_zero
  change det3 p (sphereVec (x 2) - sphereVec (x 0)) (sphereVec (x 3) - sphereVec (x 0)) = 0
  simp only [det3, hx, hy, hz, zero_mul, sub_self, zero_add]

private def edgeSum (x : Fin 4 → UnitSpherePoint) : ℝ :=
  ∑ p : Fin 4 × Fin 4, sqDist (sphereVec (x p.1)) (sphereVec (x p.2))

private lemma continuous_edgeSum : Continuous edgeSum := by
  exact continuous_finsetSum _ (fun p _ => continuous_sphereSqDist p.1 p.2)

private lemma edge_le_edgeSum (x : Fin 4 → UnitSpherePoint) (i j : Fin 4) :
    sqDist (sphereVec (x i)) (sphereVec (x j)) ≤ edgeSum x := by
  unfold edgeSum
  exact Finset.single_le_sum (fun p _ => sqDist_nonneg _ _) (Finset.mem_univ (i, j))

private lemma sphereTetScore_le_edgeSum_bound (x : Fin 4 → UnitSpherePoint)
    (hS : edgeSum x < 4) : sphereTetScore x ≤
      Real.sqrt (edgeSum x) / (8 * Real.sqrt (4 - edgeSum x)) := by
  let edge (i j : Fin 4) := sqDist (sphereVec (x i)) (sphereVec (x j))
  obtain ⟨⟨i, j⟩, -, hij⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4 × Fin 4))
    (fun p => edge p.1 p.2) Finset.univ_nonempty
  have hmax (k l : Fin 4) : edge k l ≤ edge i j := hij (k, l) (Finset.mem_univ _)
  by_cases h : 0 < edge i j
  · have hne : i ≠ j := by
      intro heq
      rw [heq] at h
      exact h.ne' (sqDist_self _)
    obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_first_pair_four i j hne
    have hdist : edge (σ 0) (σ 1) = edge i j := by rw [hσ0, hσ1]
    have hcut (k l : Fin 4) : edge (σ k) (σ l) ≤ edge (σ 0) (σ 1) := by
      rw [hdist]
      exact hmax _ _
    have hLS : edge i j ≤ edgeSum x := edge_le_edgeSum x i j
    have hL4 : edge (σ 0) (σ 1) < 4 := by rw [hdist]; exact hLS.trans_lt hS
    have hL0 : 0 < edge (σ 0) (σ 1) := by rw [hdist]; exact h
    have hbnd := tetScore_le_chord_bound (sphereVec_normSq (x (σ 0)))
      (sphereVec_normSq (x (σ 1))) (sphereVec_normSq (x (σ 2)))
      (sphereVec_normSq (x (σ 3))) hL0 hL4
      (hcut 0 2) (hcut 1 2) (hcut 0 3) (hcut 1 3)
    change sphereTetScore (x ∘ σ) ≤
      Real.sqrt (edge (σ 0) (σ 1)) / (8 * Real.sqrt (4 - edge (σ 0) (σ 1))) at hbnd
    rw [sphereTetScore_perm, hdist] at hbnd
    apply hbnd.trans
    have hden : 0 < 8 * Real.sqrt (4 - edgeSum x) := by positivity
    have hden' : 0 < 8 * Real.sqrt (4 - edge i j) := by
      rw [hdist] at hL4
      positivity
    apply (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hLS) hden'.le).trans
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hden
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith only [hLS])) (by norm_num))
  · have hz : edge 0 1 = 0 :=
      le_antisymm ((hmax 0 1).trans (le_of_not_gt h)) (sqDist_nonneg _ _)
    rw [sphereTetScore_zero_of_first_sqDist_eq_zero hz]
    positivity

private lemma sphereTetScore_continuousAt_of_first_edge {x : Fin 4 → UnitSpherePoint}
    (hx : 0 < sqDist (sphereVec (x 0)) (sphereVec (x 1))) :
    ContinuousAt sphereTetScore x := by
  let A (y : Fin 4 → UnitSpherePoint) :=
    tetDoubleArea (sphereVec (y 0)) (sphereVec (y 1)) (sphereVec (y 2)) (sphereVec (y 3))
  let D (y : Fin 4 → UnitSpherePoint) :=
    tetDet (sphereVec (y 0)) (sphereVec (y 1)) (sphereVec (y 2)) (sphereVec (y 3))
  let L (y : Fin 4 → UnitSpherePoint) := sqDist (sphereVec (y 0)) (sphereVec (y 1))
  have hA : ContinuousAt A x := continuous_rawArea.continuousAt
  have hD : ContinuousAt D x := continuous_rawVolume.continuousAt
  have hL : ContinuousAt L x := (continuous_sphereSqDist 0 1).continuousAt
  by_cases hA0 : A x = 0
  · have hs0 : sphereTetScore x = 0 := by
      change D x ^ 2 / A x ^ 3 = 0
      rw [hA0]
      norm_num
    have hnear := ContinuousAt.eventually_lt
      (continuousAt_const : ContinuousAt (fun _ : Fin 4 → UnitSpherePoint => (0 : ℝ)) x) hL hx
    have hupper : ContinuousAt (fun y => A y / (16 * L y)) x :=
      hA.div (continuousAt_const.mul hL) (mul_ne_zero (by norm_num) hx.ne')
    have hupper' : Tendsto (fun y => A y / (16 * L y)) (𝓝 x) (𝓝 0) := by
      simpa only [hA0, zero_div] using hupper.tendsto
    change Tendsto sphereTetScore (𝓝 x) (𝓝 (sphereTetScore x))
    rw [hs0]
    refine Filter.Tendsto.squeeze' tendsto_const_nhds hupper' ?_ ?_
    · exact Eventually.of_forall sphereTetScore_nonneg
    · filter_upwards [hnear] with y hy
      exact tetScore_le_area_div_edgeSq hy
  · change ContinuousAt (fun y => D y ^ 2 / A y ^ 3) x
    exact (hD.pow 2).div (hA.pow 3) (pow_ne_zero _ hA0)

set_option maxHeartbeats 1000000 in
-- The reordering of the four coordinates requires unfolding the composed functions.
theorem continuous_sphereTetScore : Continuous sphereTetScore := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hex : ∃ i j : Fin 4, 0 < sqDist (sphereVec (x i)) (sphereVec (x j))
  · obtain ⟨i, j, hij⟩ := hex
    have hne : i ≠ j := by
      intro h
      rw [h, sqDist_self] at hij
      exact (lt_irrefl _ hij).elim
    obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_first_pair_four i j hne
    have hFirst : 0 < sqDist (sphereVec ((x ∘ σ) 0)) (sphereVec ((x ∘ σ) 1)) := by
      simpa only [Function.comp_apply, hσ0, hσ1] using hij
    have h := (sphereTetScore_continuousAt_of_first_edge hFirst).comp
      (f := fun y : Fin 4 → UnitSpherePoint => y ∘ σ)
      (continuous_relabel σ).continuousAt
    exact h.congr (Eventually.of_forall fun y => sphereTetScore_perm y σ)
  · have hz (i j : Fin 4) : sqDist (sphereVec (x i)) (sphereVec (x j)) = 0 :=
      le_antisymm (le_of_not_gt (fun h => hex ⟨i, j, h⟩)) (sqDist_nonneg _ _)
    have hscore : sphereTetScore x = 0 := sphereTetScore_zero_of_first_sqDist_eq_zero (hz 0 1)
    have hsum : edgeSum x = 0 := by
      unfold edgeSum
      exact Finset.sum_eq_zero (fun p _ => hz p.1 p.2)
    have hnear : ∀ᶠ y in 𝓝 x, edgeSum y < 4 := by
      apply continuous_edgeSum.continuousAt.eventually_lt continuousAt_const
      rw [hsum]
      norm_num
    let f (y : Fin 4 → UnitSpherePoint) := Real.sqrt (edgeSum y) / (8 * Real.sqrt (4 - edgeSum y))
    have hF : ContinuousAt f x := by
      have hNum := continuous_edgeSum.continuousAt (x := x) |>.sqrt
      have hDen : ContinuousAt (fun y => 8 * Real.sqrt (4 - edgeSum y)) x :=
        continuousAt_const.mul ((continuousAt_const.sub continuous_edgeSum.continuousAt).sqrt)
      exact hNum.div hDen (by rw [hsum]; positivity)
    have hF' : Tendsto f (𝓝 x) (𝓝 0) := by
      simpa only [f, hsum, Real.sqrt_zero, zero_div] using hF.tendsto
    change Tendsto sphereTetScore (𝓝 x) (𝓝 (sphereTetScore x))
    rw [hscore]
    exact Filter.Tendsto.squeeze' tendsto_const_nhds hF'
      (Eventually.of_forall sphereTetScore_nonneg)
      (hnear.mono fun y hy => sphereTetScore_le_edgeSum_bound y hy)

/-- Unit sphere realization of a concrete Cartesian vector. -/
noncomputable def unitSpherePointOfVec (v : Vec3) (hv : v.normSq = 1) : UnitSpherePoint := by
  let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2
    (fun i => if i = 0 then v.x else if i = 1 then v.y else v.z)
  refine ⟨p, mem_sphere_zero_iff_norm.mpr ?_⟩
  have h := EuclideanSpace.real_norm_sq_eq p
  change v.x ^ 2 + v.y ^ 2 + v.z ^ 2 = 1 at hv
  rw [Fin.sum_univ_three] at h
  change ‖p‖ ^ 2 = v.x ^ 2 + v.y ^ 2 + v.z ^ 2 at h
  rw [hv] at h
  exact (pow_left_inj₀ (norm_nonneg p) (by norm_num) (by decide : (2 : ℕ) ≠ 0)).mp
    (by simpa only [one_pow] using h)

@[simp] theorem sphereVec_unitSpherePointOfVec (v : Vec3) (hv : v.normSq = 1) :
    sphereVec (unitSpherePointOfVec v hv) = v := by cases v; rfl

private def tetraPick (a b c d : Fin 6) (x : Fin 6 → UnitSpherePoint) (i : Fin 4) :
    UnitSpherePoint :=
  if i = 0 then x a else if i = 1 then x b else if i = 2 then x c else x d

private theorem continuous_tetraPick (a b c d : Fin 6) : Continuous (tetraPick a b c d) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_apply a
  · exact continuous_apply b
  · exact continuous_apply c
  · exact continuous_apply d

set_option maxHeartbeats 1000000 in
-- Check the coordinate selectors before applying composition.
private lemma continuous_sphereTetTerm (a b c d : Fin 6) :
    Continuous fun x : Fin 6 → UnitSpherePoint =>
      tetScore (sphereVec (x a)) (sphereVec (x b)) (sphereVec (x c)) (sphereVec (x d)) := by
  change Continuous (sphereTetScore ∘ tetraPick a b c d)
  exact continuous_sphereTetScore.comp (continuous_tetraPick a b c d)

set_option maxHeartbeats 1000000 in
-- Check the coordinate selectors before applying composition.
@[fun_prop] private lemma continuous_sphereTetDetTerm (a b c d : Fin 6) :
    Continuous fun x : Fin 6 → UnitSpherePoint =>
      tetDet (sphereVec (x a)) (sphereVec (x b)) (sphereVec (x c)) (sphereVec (x d)) := by
  change Continuous ((fun x : Fin 4 → UnitSpherePoint =>
    tetDet (sphereVec (x 0)) (sphereVec (x 1)) (sphereVec (x 2)) (sphereVec (x 3))) ∘
      tetraPick a b c d)
  exact continuous_rawVolume.comp (continuous_tetraPick a b c d)

set_option maxHeartbeats 1000000 in
-- The volume moment is an explicit sum over all fifteen tetrahedra.
theorem continuous_sphereTetraSqSum :
    Continuous fun x : Fin 6 → UnitSpherePoint =>
      tetraSqSum (sphereVec (x 0)) (sphereVec (x 1)) (sphereVec (x 2))
        (sphereVec (x 3)) (sphereVec (x 4)) (sphereVec (x 5)) := by
  unfold tetraSqSum
  fun_prop

theorem continuous_sphereSixScore :
    Continuous fun x : Fin 6 → UnitSpherePoint => sixScore (sphereVec ∘ x) := by
  exact continuous_finsetSum fourLabels
    (fun t _ => continuous_sphereTetTerm t.1 t.2.1 t.2.2.1 t.2.2.2)

theorem continuous_sphereMeanSphericity :
    Continuous fun x : Fin 6 → UnitSpherePoint => meanSphericity (sphereVec ∘ x) := by
  unfold meanSphericity
  exact continuous_const.mul continuous_sphereSixScore

/-- The sphere constraint and continuity ensure attainment of the global maximum. -/
theorem exists_meanSphericity_max :
    ∃ x : Fin 6 → Vec3, (∀ i, (x i).normSq = 1) ∧
      ∀ y : Fin 6 → Vec3, (∀ i, (y i).normSq = 1) →
        meanSphericity y ≤ meanSphericity x := by
  let p := unitSpherePointOfVec ⟨1, 0, 0⟩ (by norm_num [Vec3.normSq])
  have hu : (Set.univ : Set (Fin 6 → UnitSpherePoint)).Nonempty :=
    ⟨fun _ => p, Set.mem_univ _⟩
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn hu
    continuous_sphereMeanSphericity.continuousOn
  refine ⟨sphereVec ∘ x, fun i => sphereVec_normSq (x i), ?_⟩
  intro y hy
  let y' (i : Fin 6) := unitSpherePointOfVec (y i) (hy i)
  have hEq : sphereVec ∘ y' = y := by
    funext i
    exact sphereVec_unitSpherePointOfVec (y i) (hy i)
  have hm : meanSphericity (sphereVec ∘ y') ≤ meanSphericity (sphereVec ∘ x) :=
    hx (Set.mem_univ y')
  rwa [hEq] at hm

end Protect4
