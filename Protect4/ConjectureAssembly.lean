import Protect4.SOSCert6to4
import Protect4.FiveDimChart
import Protect4.Relabeling
import Protect4.Octahedron

/-!
# Top-Level Assembly of `Protect4Conjecture` from Four 5D Chart Obligations

Reduces the entire six-point `Protect4Conjecture` (both the sharp octahedral upper bound and
exact equality rigidity `↔ IsOctahedron x`) to four explicit 5D inequalities on the rational
stereographic charts `chart5S` and `chart5N`:

1. `hLocalT1`: local punctured neighborhood around `T_1` (`(0, 0, 0, 0, 0)` in `chart5S`),
2. `hLocalT0`: local punctured neighborhood around `T_0` (`(0, 0, 0, -1, 0)` in `chart5S`),
3. `hBulkS`: exterior of both local neighborhoods in `InDomain5S`,
4. `hBulkN`: all of `InDomain5N`.
-/

namespace Protect4

/-! ### 1. Exact Octahedral Values and `S_4` Symmetry of `tetScore` -/

/-- Full `S_4` permutation invariance of `tetScore`. -/
theorem tetScore_perm (x : Fin 4 → Vec3) (σ : Equiv.Perm (Fin 4)) :
    tetScore (x (σ 0)) (x (σ 1)) (x (σ 2)) (x (σ 3)) = tetScore (x 0) (x 1) (x 2) (x 3) :=
  tetraExpression_perm tetScore tetScore_swap₁ tetScore_swap₂ tetScore_swap₃ x σ

/-- Exact `tetScore` at `chart5S 0 0 0 0 0` (`T_1` representative) equals `G_oct / 12`. -/
lemma tetScore_chart5S_zero :
    let P := chart5S 0 0 0 0 0
    tetScore (P 0) (P 1) (P 2) (P 3) = (6 / (2 + Real.sqrt 3) ^ 3) / 12 := by
  dsimp only
  norm_num [chart5S, tetScore, tetDet, tetDoubleArea, faceDoubleArea, Vec3.cross, Vec3.normSq,
    det3]
  have h : (0 : ℝ) < 2 + Real.sqrt 3 := by positivity
  field_simp
  ring

/-- Exact `phi4` at `chart5S 0 0 0 0 0` (`T_1` representative) equals `G_oct / 12`. -/
lemma phi4_chart5S_zero :
    let P := chart5S 0 0 0 0 0
    phi4 (P 0) (P 1) (P 2) (P 3) = (6 / (2 + Real.sqrt 3) ^ 3) / 12 := by
  let T1 : Fin 4 → Vec3 := ![⟨1, 0, 0⟩, ⟨-1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩]
  have hT1u : ∀ i, (T1 i).normSq = 1 := by
    intro i; fin_cases i <;> norm_num [T1, Vec3.normSq]
  have hdot : ∀ i j,
      (chart5S 0 0 0 0 0 i).dot (chart5S 0 0 0 0 0 j) = (T1 i).dot (T1 j) := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [chart5S, T1, Vec3.dot]
  dsimp only
  rw [phi4_eq_of_dot_eq (chart5S_unit 0 0 0 0 0) hT1u hdot]
  exact phi4_T1_eq

/-- Exact `tetScore` at `chart5S 0 0 0 (-1) 0` (`T_0` representative) equals `0`. -/
lemma tetScore_chart5S_T0 :
    let P := chart5S 0 0 0 (-1) 0
    tetScore (P 0) (P 1) (P 2) (P 3) = 0 := by
  apply tetScore_eq_zero_of_tetDet_eq_zero
  norm_num [chart5S, tetDet, det3]

/-- Exact `phi4` at `chart5S 0 0 0 (-1) 0` (`T_0` representative) equals `0`. -/
lemma phi4_chart5S_T0 :
    let P := chart5S 0 0 0 (-1) 0
    phi4 (P 0) (P 1) (P 2) (P 3) = 0 := by
  let T0 : Fin 4 → Vec3 := ![⟨1, 0, 0⟩, ⟨-1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, -1, 0⟩]
  have hT0u : ∀ i, (T0 i).normSq = 1 := by
    intro i; fin_cases i <;> norm_num [T0, Vec3.normSq]
  have hdot : ∀ i j,
      (chart5S 0 0 0 (-1) 0 i).dot (chart5S 0 0 0 (-1) 0 j) = (T0 i).dot (T0 j) := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [chart5S, T0, Vec3.dot]
  dsimp only
  rw [phi4_eq_of_dot_eq (chart5S_unit 0 0 0 (-1) 0) hT0u hdot]
  exact phi4_T0_eq

/-! ### 2. Global 4-Point Inequality & Equality Characterization -/

section Assembly
attribute [local irreducible] phi4 tetScore chart5S chart5N

/-- Any four unit vectors satisfy `tetScore ≤ phi4`, with equality forcing all off-diagonal
dot products to lie in `{0, -1}`, assuming the four 5D chart bounds. -/
theorem tetScore_le_phi4_of_chart5_bounds
    (r1 r0 : ℝ)
    (hLocalT1 : ∀ u1 v1 t2 u3 v3 : ℝ,
      |u1| ≤ r1 → |v1| ≤ r1 → |t2| ≤ r1 → |u3| ≤ r1 → |v3| ≤ r1 →
      (u1 ≠ 0 ∨ v1 ≠ 0 ∨ t2 ≠ 0 ∨ u3 ≠ 0 ∨ v3 ≠ 0) →
      let P := chart5S u1 v1 t2 u3 v3
      tetScore (P 0) (P 1) (P 2) (P 3) < phi4 (P 0) (P 1) (P 2) (P 3))
    (hLocalT0 : ∀ u1 v1 t2 u3 v3 : ℝ,
      |u1| ≤ r0 → |v1| ≤ r0 → |t2| ≤ r0 → -1 ≤ u3 → u3 ≤ -1 + r0 → |v3| ≤ r0 →
      (u1 ≠ 0 ∨ v1 ≠ 0 ∨ t2 ≠ 0 ∨ u3 ≠ -1 ∨ v3 ≠ 0) →
      let P := chart5S u1 v1 t2 u3 v3
      tetScore (P 0) (P 1) (P 2) (P 3) < phi4 (P 0) (P 1) (P 2) (P 3))
    (hBulkS : ∀ u1 v1 t2 u3 v3 : ℝ,
      InDomain5S u1 v1 t2 u3 v3 →
      ¬(|u1| ≤ r1 ∧ |v1| ≤ r1 ∧ |t2| ≤ r1 ∧ |u3| ≤ r1 ∧ |v3| ≤ r1) →
      ¬(|u1| ≤ r0 ∧ |v1| ≤ r0 ∧ |t2| ≤ r0 ∧ -1 ≤ u3 ∧ u3 ≤ -1 + r0 ∧ |v3| ≤ r0) →
      let P := chart5S u1 v1 t2 u3 v3
      tetScore (P 0) (P 1) (P 2) (P 3) < phi4 (P 0) (P 1) (P 2) (P 3))
    (hBulkN : ∀ u1 v1 t2 u3 v3 : ℝ,
      InDomain5N u1 v1 t2 u3 v3 →
      let P := chart5N u1 v1 t2 u3 v3
      tetScore (P 0) (P 1) (P 2) (P 3) < phi4 (P 0) (P 1) (P 2) (P 3))
    (y : Fin 4 → Vec3) (hy : ∀ i, (y i).normSq = 1) :
    tetScore (y 0) (y 1) (y 2) (y 3) ≤ phi4 (y 0) (y 1) (y 2) (y 3) ∧
      (tetScore (y 0) (y 1) (y 2) (y 3) = phi4 (y 0) (y 1) (y 2) (y 3) →
        ∀ i j, i ≠ j → (y i).dot (y j) = 0 ∨ (y i).dot (y j) = -1) := by
  obtain ⟨σ, u1, v1, t2, u3, v3, hcase⟩ := exists_chart5_equiv y hy
  have hyσ : ∀ i, (y (σ i)).normSq = 1 := fun i => hy (σ i)
  have transfer : ∀ (P : Fin 4 → Vec3),
      (∀ i, (P i).normSq = 1) →
      (∀ i j, (y (σ i)).dot (y (σ j)) = (P i).dot (P j)) →
      tetScore (y 0) (y 1) (y 2) (y 3) = tetScore (P 0) (P 1) (P 2) (P 3) ∧
      phi4 (y 0) (y 1) (y 2) (y 3) = phi4 (P 0) (P 1) (P 2) (P 3) := by
    intro P hPu hdot
    constructor
    · rw [← tetScore_perm y σ]
      exact tetScore_eq_of_dot_eq (x := fun i => y (σ i)) hyσ hPu hdot
    · rw [← phi4_perm y σ]
      exact phi4_eq_of_dot_eq (x := fun i => y (σ i)) hyσ hPu hdot
  have transferDots : ∀ (P : Fin 4 → Vec3),
      (∀ i j, (y (σ i)).dot (y (σ j)) = (P i).dot (P j)) →
      (∀ i j, i ≠ j → (P i).dot (P j) = 0 ∨ (P i).dot (P j) = -1) →
      ∀ i j, i ≠ j → (y i).dot (y j) = 0 ∨ (y i).dot (y j) = -1 := by
    intro P hdot hPd i j hij
    have hne : σ.symm i ≠ σ.symm j := fun h => hij (σ.symm.injective h)
    have h1 := hdot (σ.symm i) (σ.symm j)
    simp only [Equiv.apply_symm_apply] at h1
    rw [h1]
    exact hPd (σ.symm i) (σ.symm j) hne
  rcases hcase with ⟨hdomS, hdotS⟩ | ⟨hdomN, hdotN⟩
  · obtain ⟨hS_eq, hPhi_eq⟩ := transfer (chart5S u1 v1 t2 u3 v3) (chart5S_unit u1 v1 t2 u3 v3) hdotS
    rw [hS_eq, hPhi_eq]
    by_cases hT1 : u1 = 0 ∧ v1 = 0 ∧ t2 = 0 ∧ u3 = 0 ∧ v3 = 0
    · rcases hT1 with ⟨rfl, rfl, rfl, rfl, rfl⟩
      refine ⟨?_, fun _ => transferDots _ hdotS chart5S_zero_dots⟩
      rw [tetScore_chart5S_zero, phi4_chart5S_zero]
    · by_cases hT0 : u1 = 0 ∧ v1 = 0 ∧ t2 = 0 ∧ u3 = -1 ∧ v3 = 0
      · rcases hT0 with ⟨rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨?_, fun _ => transferDots _ hdotS chart5S_T0_dots⟩
        rw [tetScore_chart5S_T0, phi4_chart5S_T0]
      · have hne1 : u1 ≠ 0 ∨ v1 ≠ 0 ∨ t2 ≠ 0 ∨ u3 ≠ 0 ∨ v3 ≠ 0 := by
          by_contra h
          push Not at h
          exact hT1 h
        have hne0 : u1 ≠ 0 ∨ v1 ≠ 0 ∨ t2 ≠ 0 ∨ u3 ≠ -1 ∨ v3 ≠ 0 := by
          by_contra h
          push Not at h
          exact hT0 h
        have hlt :
            tetScore (chart5S u1 v1 t2 u3 v3 0) (chart5S u1 v1 t2 u3 v3 1)
              (chart5S u1 v1 t2 u3 v3 2) (chart5S u1 v1 t2 u3 v3 3) <
            phi4 (chart5S u1 v1 t2 u3 v3 0) (chart5S u1 v1 t2 u3 v3 1)
              (chart5S u1 v1 t2 u3 v3 2) (chart5S u1 v1 t2 u3 v3 3) := by
          by_cases hB1 : |u1| ≤ r1 ∧ |v1| ≤ r1 ∧ |t2| ≤ r1 ∧ |u3| ≤ r1 ∧ |v3| ≤ r1
          · exact hLocalT1 u1 v1 t2 u3 v3 hB1.1 hB1.2.1 hB1.2.2.1 hB1.2.2.2.1 hB1.2.2.2.2 hne1
          · by_cases hB0 : |u1| ≤ r0 ∧ |v1| ≤ r0 ∧ |t2| ≤ r0 ∧
                -1 ≤ u3 ∧ u3 ≤ -1 + r0 ∧ |v3| ≤ r0
            · exact hLocalT0 u1 v1 t2 u3 v3 hB0.1 hB0.2.1 hB0.2.2.1 hB0.2.2.2.1
                hB0.2.2.2.2.1 hB0.2.2.2.2.2 hne0
            · exact hBulkS u1 v1 t2 u3 v3 hdomS hB1 hB0
        exact ⟨hlt.le, fun heq => (hlt.ne heq).elim⟩
  · obtain ⟨hS_eq, hPhi_eq⟩ := transfer (chart5N u1 v1 t2 u3 v3) (chart5N_unit u1 v1 t2 u3 v3) hdotN
    rw [hS_eq, hPhi_eq]
    have hlt := hBulkN u1 v1 t2 u3 v3 hdomN
    exact ⟨hlt.le, fun heq => (hlt.ne heq).elim⟩

/-! ### 3. Finite Label Covering & End-to-End `Protect4Conjecture` Assembly -/

/-- Every pair of distinct indices in `Fin 6` appears in some 4-tuple of `fourLabels`. -/
theorem exists_fourLabels_of_ne (i j : Fin 6) (hij : i ≠ j) :
    ∃ t ∈ fourLabels, ∃ a b : Fin 4, a ≠ b ∧
      (![t.1, t.2.1, t.2.2.1, t.2.2.2] : Fin 4 → Fin 6) a = i ∧
      (![t.1, t.2.1, t.2.2.1, t.2.2.2] : Fin 4 → Fin 6) b = j := by
  rw [fourLabels_eq]
  revert i j hij
  decide

/-- The four-point statement proved by the external interval argument in PROOF.md. -/
def FourPointBound : Prop :=
  ∀ y : Fin 4 → Vec3, (∀ i, (y i).normSq = 1) →
    tetScore (y 0) (y 1) (y 2) (y 3) ≤ phi4 (y 0) (y 1) (y 2) (y 3) ∧
      (tetScore (y 0) (y 1) (y 2) (y 3) = phi4 (y 0) (y 1) (y 2) (y 3) →
        ∀ i j, i ≠ j → (y i).dot (y j) = 0 ∨ (y i).dot (y j) = -1)

/-- The reduction is independent of how the four unit vectors are parametrized. -/
theorem protect4Conjecture_of_four_point (h : FourPointBound) : Protect4Conjecture := by
  intro x hx
  have h4 (t : Fin 6 × Fin 6 × Fin 6 × Fin 6) :
      tetScore (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) ≤
        phi4 (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) ∧
      (tetScore (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) =
        phi4 (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) →
        ∀ a b : Fin 4, a ≠ b →
          ((![x t.1, x t.2.1, x t.2.2.1, x t.2.2.2] : Fin 4 → Vec3) a).dot
            ((![x t.1, x t.2.1, x t.2.2.1, x t.2.2.2] : Fin 4 → Vec3) b) = 0 ∨
          ((![x t.1, x t.2.1, x t.2.2.1, x t.2.2.2] : Fin 4 → Vec3) a).dot
            ((![x t.1, x t.2.1, x t.2.2.1, x t.2.2.2] : Fin 4 → Vec3) b) = -1) := by
    let y : Fin 4 → Vec3 := ![x t.1, x t.2.1, x t.2.2.1, x t.2.2.2]
    have hy : ∀ a, (y a).normSq = 1 := by
      intro a; fin_cases a <;> exact hx _
    have hy0 : y 0 = x t.1 := rfl
    have hy1 : y 1 = x t.2.1 := rfl
    have hy2 : y 2 = x t.2.2.1 := rfl
    have hy3 : y 3 = x t.2.2.2 := rfl
    have hres := h y hy
    rw [hy0, hy1, hy2, hy3] at hres
    exact hres
  have hsix_le_phi :
      sixScore x ≤ ∑ t ∈ fourLabels, phi4 (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) :=
    Finset.sum_le_sum (fun t _ => (h4 t).1)
  have hphi_le_oct := sum_phi4_le_oct x
  have hsix_le_oct : sixScore x ≤ 6 / (2 + Real.sqrt 3) ^ 3 :=
    hsix_le_phi.trans hphi_le_oct
  have hfac_pos : (0 : ℝ) < 8 * Real.pi / 15 := by positivity
  have hconst_eq :
      (8 * Real.pi / 15) * (6 / (2 + Real.sqrt 3) ^ 3) =
        16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) := by
    have hden : (0 : ℝ) < 2 + Real.sqrt 3 := by positivity
    field_simp
    ring
  constructor
  · rw [meanSphericity, ← hconst_eq]
    exact mul_le_mul_of_nonneg_left hsix_le_oct hfac_pos.le
  · constructor
    · intro hmean
      rw [meanSphericity, ← hconst_eq] at hmean
      have hsix_eq : sixScore x = 6 / (2 + Real.sqrt 3) ^ 3 :=
        mul_left_cancel₀ hfac_pos.ne' hmean
      have hsum_eq :
          ∑ t ∈ fourLabels, tetScore (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) =
            ∑ t ∈ fourLabels, phi4 (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) := by
        change sixScore x = _
        linarith only [hsix_le_phi, hphi_le_oct, hsix_eq]
      have hterm_eq :
          ∀ t ∈ fourLabels,
            tetScore (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) =
              phi4 (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) :=
        (Finset.sum_eq_sum_iff_of_le (fun t _ => (h4 t).1)).mp hsum_eq
      apply isOctahedron_of_dots_zero_or_neg_one x hx
      intro i j hij
      obtain ⟨t, ht, a, b, hab, ha, hb⟩ := exists_fourLabels_of_ne i j hij
      have hdots := (h4 t).2 (hterm_eq t ht) a b hab
      have hmap (k : Fin 4) :
          (![x t.1, x t.2.1, x t.2.2.1, x t.2.2.2] : Fin 4 → Vec3) k =
            x ((![t.1, t.2.1, t.2.2.1, t.2.2.2] : Fin 4 → Fin 6) k) := by
        fin_cases k <;> rfl
      rw [hmap a, hmap b, ha, hb] at hdots
      exact hdots
    · exact meanSphericity_eq_of_isOctahedron

/-- **End-to-End Assembly of `Protect4Conjecture`**: the four verified 5D chart bounds
imply both the sharp octahedral upper bound and exact equality rigidity `↔ IsOctahedron x`. -/
theorem protect4Conjecture_of_chart5_bounds
    (r1 r0 : ℝ)
    (hLocalT1 : ∀ u1 v1 t2 u3 v3 : ℝ,
      |u1| ≤ r1 → |v1| ≤ r1 → |t2| ≤ r1 → |u3| ≤ r1 → |v3| ≤ r1 →
      (u1 ≠ 0 ∨ v1 ≠ 0 ∨ t2 ≠ 0 ∨ u3 ≠ 0 ∨ v3 ≠ 0) →
      let P := chart5S u1 v1 t2 u3 v3
      tetScore (P 0) (P 1) (P 2) (P 3) < phi4 (P 0) (P 1) (P 2) (P 3))
    (hLocalT0 : ∀ u1 v1 t2 u3 v3 : ℝ,
      |u1| ≤ r0 → |v1| ≤ r0 → |t2| ≤ r0 → -1 ≤ u3 → u3 ≤ -1 + r0 → |v3| ≤ r0 →
      (u1 ≠ 0 ∨ v1 ≠ 0 ∨ t2 ≠ 0 ∨ u3 ≠ -1 ∨ v3 ≠ 0) →
      let P := chart5S u1 v1 t2 u3 v3
      tetScore (P 0) (P 1) (P 2) (P 3) < phi4 (P 0) (P 1) (P 2) (P 3))
    (hBulkS : ∀ u1 v1 t2 u3 v3 : ℝ,
      InDomain5S u1 v1 t2 u3 v3 →
      ¬(|u1| ≤ r1 ∧ |v1| ≤ r1 ∧ |t2| ≤ r1 ∧ |u3| ≤ r1 ∧ |v3| ≤ r1) →
      ¬(|u1| ≤ r0 ∧ |v1| ≤ r0 ∧ |t2| ≤ r0 ∧ -1 ≤ u3 ∧ u3 ≤ -1 + r0 ∧ |v3| ≤ r0) →
      let P := chart5S u1 v1 t2 u3 v3
      tetScore (P 0) (P 1) (P 2) (P 3) < phi4 (P 0) (P 1) (P 2) (P 3))
    (hBulkN : ∀ u1 v1 t2 u3 v3 : ℝ,
      InDomain5N u1 v1 t2 u3 v3 →
      let P := chart5N u1 v1 t2 u3 v3
      tetScore (P 0) (P 1) (P 2) (P 3) < phi4 (P 0) (P 1) (P 2) (P 3)) :
    Protect4Conjecture := by
  exact protect4Conjecture_of_four_point
    (tetScore_le_phi4_of_chart5_bounds r1 r0 hLocalT1 hLocalT0 hBulkS hBulkN)

end Assembly

end Protect4
