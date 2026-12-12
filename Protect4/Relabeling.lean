import Protect4.CenterTheorem

/-! The six-point score is invariant under a permutation of the labels. -/

namespace Protect4

private noncomputable def swappedScore (x : Fin 6 → Vec3) (i j k l : Fin 6) : ℝ :=
  tetScore (x i) (x j) (x k) (x l)

private lemma tetScore_sort₁ (x : Fin 6 → Vec3) (i j k l : Fin 6) (_h : j < i) :
    tetScore (x i) (x j) (x k) (x l) = swappedScore x j i k l :=
  tetScore_swap₁ (x j) (x i) (x k) (x l)

private lemma tetScore_sort₂ (x : Fin 6 → Vec3) (i j k l : Fin 6) (_h : k < j) :
    tetScore (x i) (x j) (x k) (x l) = swappedScore x i k j l :=
  tetScore_swap₂ (x i) (x k) (x j) (x l)

private lemma tetScore_sort₃ (x : Fin 6 → Vec3) (i j k l : Fin 6) (_h : l < k) :
    tetScore (x i) (x j) (x k) (x l) = swappedScore x i j l k :=
  tetScore_swap₃ (x i) (x j) (x l) (x k)

set_option maxHeartbeats 4000000 in
-- Each label transposition permutes the fifteen terms of the expanded sum.
private lemma sixScore_swap (x : Fin 6 → Vec3) (i j : Fin 6) :
    sixScore (x ∘ Equiv.swap i j) = sixScore x := by
  classical
  fin_cases i <;> fin_cases j <;>
    norm_num [sixScore, fourLabels_eq, Finset.sum_insert, Finset.sum_singleton,
      Function.comp_apply, Equiv.swap_apply_def] <;>
    (repeat'
      simp (disch := decide) only [tetScore_sort₁, tetScore_sort₂, tetScore_sort₃]
      simp only [swappedScore]) <;>
    ring

theorem sixScore_perm (x : Fin 6 → Vec3) (σ : Equiv.Perm (Fin 6)) :
    sixScore (x ∘ σ) = sixScore x := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => rfl
  | mul_swap σ i j _ h =>
    change sixScore ((x ∘ σ) ∘ Equiv.swap i j) = sixScore x
    rw [sixScore_swap, h]

theorem meanSphericity_perm (x : Fin 6 → Vec3) (σ : Equiv.Perm (Fin 6)) :
    meanSphericity (x ∘ σ) = meanSphericity x := by
  rw [meanSphericity, sixScore_perm, meanSphericity]

theorem meanSphericity_eq_of_isOctahedron {x : Fin 6 → Vec3} (h : IsOctahedron x) :
    meanSphericity x = 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) := by
  obtain ⟨a, b, c, σ, ha, hb, hc, hab, hac, hbc, hx⟩ := h
  have hσ : x ∘ σ = antipodalConfiguration a b c := funext hx
  rw [← meanSphericity_perm x σ, hσ]
  exact (antipodal_meanSphericity_le ha hb hc).2.mpr ⟨hab, hac, hbc⟩

theorem centrallySymmetric_meanSphericity_le {x : Fin 6 → Vec3}
    (h : ∃ (a b c : Vec3) (σ : Equiv.Perm (Fin 6)), x ∘ σ = antipodalConfiguration a b c)
    (hunit : ∀ i, (x i).normSq = 1) :
    meanSphericity x ≤ 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) ∧
      (meanSphericity x = 16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) ↔ IsOctahedron x) := by
  obtain ⟨a, b, c, σ, hx⟩ := h
  have hnorm (i : Fin 6) : (antipodalConfiguration a b c i).normSq = 1 := by
    rw [← hx]
    exact hunit (σ i)
  have ha : a.normSq = 1 := hnorm 0
  have hb : b.normSq = 1 := hnorm 2
  have hc : c.normSq = 1 := hnorm 4
  obtain ⟨hle, heq⟩ := antipodal_meanSphericity_le ha hb hc
  have hperm : meanSphericity x = meanSphericity (antipodalConfiguration a b c) := by
    rw [← hx, meanSphericity_perm]
  refine ⟨by rw [hperm]; exact hle, ⟨?_, meanSphericity_eq_of_isOctahedron⟩⟩
  intro hscore
  rw [hperm] at hscore
  obtain ⟨hab, hac, hbc⟩ := heq.mp hscore
  exact ⟨a, b, c, σ, ha, hb, hc, hab, hac, hbc, congrFun hx⟩

end Protect4
