import Protect4.GramScore
import Protect4.ScoreBounds

/-! Pure-polynomial degree-4 Bernstein minorants for `Real.sqrt` at `t₀ = 3, 4`,
the 6-edge collapsed-face cut, area-over-edge bound, sharp diameter cuts (`K = 29` and
`K = 100` for `0 < L ≤ 2`), concavity secant bound for `Real.sqrt`, and exact monotone
endpoint Taylor remainder bounds of orders `K = 2, 3` for `Real.sqrt`, `t⁻¹`, and `(t⁻¹)^3`. -/

namespace Protect4

/-! ### 1. Pure-polynomial degree-4 Bernstein minorants (`c₄ = 1/16`) -/

/-- Degree-4 Taylor minorant polynomial for `√3 · √t` centered at `t₀ = 3` (`c₄ = 1/16`). -/
noncomputable def P3 (t : ℝ) : ℝ :=
  -t ^ 4 / 432 + 5 * t ^ 3 / 144 - 11 * t ^ 2 / 48 + 19 * t / 16 + 3 / 4

/-- Degree-4 Taylor minorant polynomial for `2 · √t` centered at `t₀ = 4` (`c₄ = 1/16`). -/
noncomputable def P4 (t : ℝ) : ℝ :=
  -t ^ 4 / 1024 + 5 * t ^ 3 / 256 - 11 * t ^ 2 / 64 + 19 * t / 16 + 1

/-- On `[3/2, 6]`, `P3 t / √3` is nonnegative and bounded above by `√t`. -/
theorem P3_div_sqrt3_le_sqrt {t : ℝ} (hlo : 3 / 2 ≤ t) (hhi : t ≤ 6) :
    0 ≤ P3 t / Real.sqrt 3 ∧ P3 t / Real.sqrt 3 ≤ Real.sqrt t := by
  let u := t - 3 / 2
  let v := 6 - t
  have hu : 0 ≤ u := sub_nonneg.mpr hlo
  have hv : 0 ≤ v := sub_nonneg.mpr hhi
  have hP3_nonneg : 0 ≤ P3 t := by
    have hid : P3 t =
        181 / 34992 * v ^ 4 + 497 / 17496 * u * v ^ 3 + 143 / 2916 * u ^ 2 * v ^ 2 +
        167 / 4374 * u ^ 3 * v + 22 / 2187 * u ^ 4 := by
      dsimp [P3, u, v]; ring
    rw [hid]; positivity
  have hsq_diff : 0 ≤ 3 * t - P3 t ^ 2 := by
    have hid : 3 * t - P3 t ^ 2 = (t - 3) ^ 4 * (
        7 / 15116544 * v ^ 4 + 169 / 3779136 * u * v ^ 3 + 137 / 1259712 * u ^ 2 * v ^ 2 +
        47 / 472392 * u ^ 3 * v + 7 / 236196 * u ^ 4) := by
      dsimp [P3, u, v]; ring
    rw [hid]; positivity
  have hs3 : 0 < Real.sqrt 3 := by positivity
  refine ⟨div_nonneg hP3_nonneg hs3.le, ?_⟩
  apply (pow_le_pow_iff_left₀ (div_nonneg hP3_nonneg hs3.le) (Real.sqrt_nonneg t)
    (by decide : (2 : ℕ) ≠ 0)).1
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    Real.sq_sqrt (by linarith only [hlo] : 0 ≤ t), div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
  linarith only [hsq_diff]

/-- On `[2, 6]`, `P4 t / 2` is nonnegative and bounded above by `√t`. -/
theorem P4_div_two_le_sqrt {t : ℝ} (hlo : 2 ≤ t) (hhi : t ≤ 6) :
    0 ≤ P4 t / 2 ∧ P4 t / 2 ≤ Real.sqrt t := by
  let u := t - 2
  let v := 6 - t
  have hu : 0 ≤ u := sub_nonneg.mpr hlo
  have hv : 0 ≤ v := sub_nonneg.mpr hhi
  have hP4_nonneg : 0 ≤ P4 t := by
    have hid : P4 t =
        181 / 16384 * v ^ 4 + 113 / 2048 * u * v ^ 3 + 773 / 8192 * u ^ 2 * v ^ 2 +
        9 / 128 * u ^ 3 * v + 313 / 16384 * u ^ 4 := by
      dsimp [P4, u, v]; ring
    rw [hid]; positivity
  have hsq_diff : 0 ≤ 4 * t - P4 t ^ 2 := by
    have hid : 4 * t - P4 t ^ 2 = (t - 4) ^ 4 * (
        7 / 16777216 * v ^ 4 + 115 / 4194304 * u * v ^ 3 + 593 / 8388608 * u ^ 2 * v ^ 2 +
        271 / 4194304 * u ^ 3 * v + 335 / 16777216 * u ^ 4) := by
      dsimp [P4, u, v]; ring
    rw [hid]; positivity
  refine ⟨by linarith only [hP4_nonneg], ?_⟩
  apply (pow_le_pow_iff_left₀ (by linarith only [hP4_nonneg]) (Real.sqrt_nonneg t)
    (by decide : (2 : ℕ) ≠ 0)).1
  rw [div_pow, Real.sq_sqrt (by linarith only [hlo] : 0 ≤ t)]
  linarith only [hsq_diff]

/-! ### 2. Six-edge collapsed-face cut and sharp diameter cut (`K = 29`) -/

/-- Symmetry of squared Euclidean distance. -/
lemma sqDist_comm (a b : Vec3) : sqDist a b = sqDist b a := by
  simp only [sqDist, Vec3.normSq, sub_x, sub_y, sub_z]; ring

/-- Quadruple-product inequality: `L_{ab} · D² ≤ F_{abc}² · F_{abd}²`. -/
theorem edge_det_sq_le_face_prod (a b c d : Vec3) :
    sqDist a b * tetDet a b c d ^ 2 ≤ faceDoubleArea a b c ^ 2 * faceDoubleArea a b d ^ 2 := by
  have hid : (b - a).normSq * det3 (b - a) (c - a) (d - a) ^ 2 +
      (((b - a).cross (c - a)).dot ((b - a).cross (d - a))) ^ 2 =
      ((b - a).cross (c - a)).normSq * ((b - a).cross (d - a)).normSq := by
    simp only [Vec3.normSq, Vec3.dot, Vec3.cross, det3]; ring
  have hs : faceDoubleArea a b c ^ 2 = ((b - a).cross (c - a)).normSq :=
    Real.sq_sqrt (normSq_nonneg _)
  have ht : faceDoubleArea a b d ^ 2 = ((b - a).cross (d - a)).normSq :=
    Real.sq_sqrt (normSq_nonneg _)
  change (b - a).normSq * det3 (b - a) (c - a) (d - a) ^ 2 ≤ _
  rw [hs, ht]
  linarith only [hid, sq_nonneg (((b - a).cross (c - a)).dot ((b - a).cross (d - a)))]

/-- Helper: `27 s t² ≤ 4 (s + t)³` for nonnegative `s, t`. -/
private lemma twentyseven_mul_sq_le_four_cube {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    27 * s * t ^ 2 ≤ 4 * (s + t) ^ 3 := by
  have hid : 4 * (s + t) ^ 3 - 27 * s * t ^ 2 = (4 * t + s) * (2 * s - t) ^ 2 := by ring
  have hnn : 0 ≤ (4 * t + s) * (2 * s - t) ^ 2 :=
    mul_nonneg (by linarith only [hs, ht]) (sq_nonneg (2 * s - t))
  linarith only [hid, hnn]

/-- Collapsed-face cut: for any positive edge `L_{ab} > 0`,
`tetScore a b c d ≤ 4 / (27 · L_{ab}) · min (F_{abc}) (F_{abd})`. -/
theorem tetScore_le_collapsed_face_cut {a b c d : Vec3} (hL : 0 < sqDist a b) :
    tetScore a b c d ≤
      4 / (27 * sqDist a b) * min (faceDoubleArea a b c) (faceDoubleArea a b d) := by
  let L := sqDist a b
  let s := faceDoubleArea a b c
  let t := faceDoubleArea a b d
  let A := tetDoubleArea a b c d
  let D := tetDet a b c d
  have hs : 0 ≤ s := faceDoubleArea_nonneg _ _ _
  have ht : 0 ≤ t := faceDoubleArea_nonneg _ _ _
  have hA : 0 ≤ A := tetDoubleArea_nonneg _ _ _ _
  have hst : L * D ^ 2 ≤ s ^ 2 * t ^ 2 := edge_det_sq_le_face_prod a b c d
  have hsum : s + t ≤ A := by
    dsimp [A, s, t, tetDoubleArea]
    linarith only [faceDoubleArea_nonneg a c d, faceDoubleArea_nonneg b c d]
  have hcube : (s + t) ^ 3 ≤ A ^ 3 := pow_le_pow_left₀ (add_nonneg hs ht) hsum 3
  have hone (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : L * D ^ 2 ≤ u ^ 2 * v ^ 2)
      (huvA : (u + v) ^ 3 ≤ A ^ 3) :
      tetScore a b c d ≤ 4 / (27 * L) * u := by
    change D ^ 2 / A ^ 3 ≤ 4 / (27 * L) * u
    rcases hA.eq_or_lt with hzero | hApos
    · rw [← hzero]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero]
      positivity
    · have h27 := twentyseven_mul_sq_le_four_cube hu hv
      have hmul : 27 * u ^ 2 * v ^ 2 ≤ 4 * u * A ^ 3 := by
        calc
          27 * u ^ 2 * v ^ 2 = u * (27 * u * v ^ 2) := by ring
          _ ≤ u * (4 * (u + v) ^ 3) := mul_le_mul_of_nonneg_left h27 hu
          _ ≤ u * (4 * A ^ 3) := mul_le_mul_of_nonneg_left (by linarith only [huvA]) hu
          _ = 4 * u * A ^ 3 := by ring
      have h27LD : 27 * L * D ^ 2 ≤ 4 * u * A ^ 3 := by nlinarith only [huv, hmul]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [h27LD]
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min (hone s t hs ht hst hcube) (hone t s ht hs ?_ ?_)
  · linarith only [hst]
  · simpa [add_comm] using hcube

/-- Positive-area collapsed-face cut: if `0 < L_{ab}` and `0 < N_lo ≤ N`, then
`tetScore a b c d ≤ F_{abc}² · F_{abd}² / (L_{ab} · N_lo³)`. -/
theorem tetScore_le_face_prod_div {a b c d : Vec3} {N_lo : ℝ}
    (hL : 0 < sqDist a b) (hN_pos : 0 < N_lo) (hN_le : N_lo ≤ tetDoubleArea a b c d) :
    tetScore a b c d ≤
      faceDoubleArea a b c ^ 2 * faceDoubleArea a b d ^ 2 / (sqDist a b * N_lo ^ 3) := by
  have hA_pos : 0 < tetDoubleArea a b c d := lt_of_lt_of_le hN_pos hN_le
  have hpow : N_lo ^ 3 ≤ tetDoubleArea a b c d ^ 3 := pow_le_pow_left₀ hN_pos.le hN_le 3
  have hst := edge_det_sq_le_face_prod a b c d
  change tetDet a b c d ^ 2 / tetDoubleArea a b c d ^ 3 ≤ _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    tetDet a b c d ^ 2 * (sqDist a b * N_lo ^ 3)
      = (sqDist a b * tetDet a b c d ^ 2) * N_lo ^ 3 := by ring
    _ ≤ (faceDoubleArea a b c ^ 2 * faceDoubleArea a b d ^ 2) * N_lo ^ 3 :=
        mul_le_mul_of_nonneg_right hst (by positivity)
    _ ≤ (faceDoubleArea a b c ^ 2 * faceDoubleArea a b d ^ 2) * tetDoubleArea a b c d ^ 3 :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Heron-normal decomposition along edge `ab`: there exists `c₀ ≥ 0` with
`c₀ ≤ F_{abc} + F_{abd}`, `F_{abc} + F_{abd} + c₀ ≤ N`, and
`4 L_{ab} D² ≤ ((F_{abc} + F_{abd})² - c₀²) · c₀²`. -/
private lemma heron_edge_normal_bound (a b c d : Vec3) :
    ∃ c0 : ℝ, 0 ≤ c0 ∧
      c0 ≤ faceDoubleArea a b c + faceDoubleArea a b d ∧
      faceDoubleArea a b c + faceDoubleArea a b d + c0 ≤ tetDoubleArea a b c d ∧
      4 * sqDist a b * tetDet a b c d ^ 2 ≤
        ((faceDoubleArea a b c + faceDoubleArea a b d) ^ 2 - c0 ^ 2) * c0 ^ 2 := by
  let n1 : Vec3 := (b - a).cross (c - a)
  let n2 : Vec3 := (d - a).cross (b - a)
  let n3 : Vec3 := (c - a).cross (d - a)
  let n4 : Vec3 := (d - b).cross (c - b)
  let n12 : Vec3 := ⟨n1.x + n2.x, n1.y + n2.y, n1.z + n2.z⟩
  let u := faceDoubleArea a b c
  let v := faceDoubleArea a b d
  let c0 := Real.sqrt n12.normSq
  have hu : 0 ≤ u := faceDoubleArea_nonneg _ _ _
  have hv : 0 ≤ v := faceDoubleArea_nonneg _ _ _
  have hc0 : 0 ≤ c0 := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = n1.normSq := Real.sq_sqrt (normSq_nonneg _)
  have hv2 : v ^ 2 = n2.normSq := by
    have hswap : n2.normSq = ((b - a).cross (d - a)).normSq := by
      simp only [n2, Vec3.cross, Vec3.normSq]; ring
    rw [hswap]
    exact Real.sq_sqrt (normSq_nonneg _)
  have hc02 : c0 ^ 2 = n12.normSq := Real.sq_sqrt (normSq_nonneg _)
  -- Triangle inequality ‖n1 + n2‖ ≤ ‖n1‖ + ‖n2‖:
  have htri12 : c0 ≤ u + v := by
    apply (pow_le_pow_iff_left₀ hc0 (add_nonneg hu hv) (by decide : (2 : ℕ) ≠ 0)).1
    rw [hc02]
    have hexp : (u + v) ^ 2 - n12.normSq = 2 * (u * v - n1.dot n2) := by
      have hn12 : n12.normSq = n1.normSq + n2.normSq + 2 * n1.dot n2 := by
        simp only [n12, Vec3.normSq, Vec3.dot]; ring
      rw [hn12, ← hu2, ← hv2]; ring
    have hcs : n1.dot n2 ≤ u * v := by
      have hcr := normSq_nonneg (n1.cross n2)
      rw [cross_normSq, ← hu2, ← hv2] at hcr
      nlinarith only [hcr, mul_nonneg hu hv]
    linarith only [hexp, hcs]
  -- Closed-surface sum n1 + n2 + n3 + n4 = 0, hence ‖n1 + n2‖ = ‖n3 + n4‖ ≤ ‖n3‖ + ‖n4‖:
  have hsum0 : n12.normSq = (⟨n3.x + n4.x, n3.y + n4.y, n3.z + n4.z⟩ : Vec3).normSq := by
    simp only [n12, n1, n2, n3, n4, Vec3.cross, Vec3.normSq, sub_x, sub_y, sub_z]; ring
  let p3 := faceDoubleArea a c d
  let p4 := faceDoubleArea b c d
  have hp3 : 0 ≤ p3 := faceDoubleArea_nonneg _ _ _
  have hp4 : 0 ≤ p4 := faceDoubleArea_nonneg _ _ _
  have hp32 : p3 ^ 2 = n3.normSq := Real.sq_sqrt (normSq_nonneg _)
  have hp42 : p4 ^ 2 = n4.normSq := by
    have hswap : n4.normSq = ((c - b).cross (d - b)).normSq := by
      simp only [n4, Vec3.cross, Vec3.normSq]; ring
    rw [hswap]
    exact Real.sq_sqrt (normSq_nonneg _)
  have htri34 : c0 ≤ p3 + p4 := by
    apply (pow_le_pow_iff_left₀ hc0 (add_nonneg hp3 hp4) (by decide : (2 : ℕ) ≠ 0)).1
    rw [hc02, hsum0]
    have hn34 : (⟨n3.x + n4.x, n3.y + n4.y, n3.z + n4.z⟩ : Vec3).normSq =
        n3.normSq + n4.normSq + 2 * n3.dot n4 := by
      simp only [Vec3.normSq, Vec3.dot]; ring
    have hcs : n3.dot n4 ≤ p3 * p4 := by
      have hcr := normSq_nonneg (n3.cross n4)
      rw [cross_normSq, ← hp32, ← hp42] at hcr
      nlinarith only [hcr, mul_nonneg hp3 hp4]
    rw [hn34, ← hp32, ← hp42]
    nlinarith only [hcs]
  -- Exact Heron identity: 4 L D² = ((u+v)² - c0²)(c0² - (u-v)²)
  have hheron : 4 * sqDist a b * tetDet a b c d ^ 2 =
      ((u + v) ^ 2 - c0 ^ 2) * (c0 ^ 2 - (u - v) ^ 2) := by
    have hdot : 2 * n1.dot n2 = c0 ^ 2 - u ^ 2 - v ^ 2 := by
      have hn12 : n12.normSq = n1.normSq + n2.normSq + 2 * n1.dot n2 := by
        simp only [n12, Vec3.normSq, Vec3.dot]; ring
      linarith only [hc02, hu2, hv2, hn12]
    have hquad : sqDist a b * tetDet a b c d ^ 2 + (n1.dot n2) ^ 2 =
        n1.normSq * n2.normSq := by
      simp only [sqDist, tetDet, n1, n2, Vec3.normSq, Vec3.dot, Vec3.cross, det3]; ring
    rw [← hu2, ← hv2] at hquad
    linear_combination 4 * hquad - (c0 ^ 2 - u ^ 2 - v ^ 2 + 2 * n1.dot n2) * hdot
  have hnonneg_fac : 0 ≤ (u + v) ^ 2 - c0 ^ 2 := by
    nlinarith only [htri12, hc0, hu, hv]
  refine ⟨c0, hc0, htri12, ?_, ?_⟩
  · dsimp [tetDoubleArea, u, v, p3, p4] at htri34 ⊢
    linarith only [htri34]
  · rw [hheron]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (u - v)]) hnonneg_fac

/-- Sharp universal volume-area-edge inequality: `108 · L_{ab} · D² ≤ N⁴`. -/
theorem one_hundred_eight_edge_det_sq_le_area_pow_four (a b c d : Vec3) :
    108 * sqDist a b * tetDet a b c d ^ 2 ≤ tetDoubleArea a b c d ^ 4 := by
  obtain ⟨c0, hc0, hcs, hsum, hheron⟩ := heron_edge_normal_bound a b c d
  let s := faceDoubleArea a b c + faceDoubleArea a b d
  have hs : 0 ≤ s := add_nonneg (faceDoubleArea_nonneg _ _ _) (faceDoubleArea_nonneg _ _ _)
  have hpoly : 27 * c0 ^ 2 * (s - c0) ≤ (s + c0) ^ 3 := by
    have hid : (s + c0) ^ 3 - 27 * c0 ^ 2 * (s - c0) = (s - 2 * c0) ^ 2 * (s + 7 * c0) := by ring
    have hnn : 0 ≤ (s - 2 * c0) ^ 2 * (s + 7 * c0) :=
      mul_nonneg (sq_nonneg (s - 2 * c0)) (by linarith only [hs, hc0])
    linarith only [hid, hnn]
  have hpow : (s + c0) ^ 4 ≤ tetDoubleArea a b c d ^ 4 :=
    pow_le_pow_left₀ (add_nonneg hs hc0) hsum 4
  have hstep : 108 * sqDist a b * tetDet a b c d ^ 2 ≤ (s + c0) ^ 4 := by
    calc
      108 * sqDist a b * tetDet a b c d ^ 2
        = 27 * (4 * sqDist a b * tetDet a b c d ^ 2) := by ring
      _ ≤ 27 * ((s ^ 2 - c0 ^ 2) * c0 ^ 2) := mul_le_mul_of_nonneg_left hheron (by norm_num)
      _ = (s + c0) * (27 * c0 ^ 2 * (s - c0)) := by ring
      _ ≤ (s + c0) * (s + c0) ^ 3 := mul_le_mul_of_nonneg_left hpoly (add_nonneg hs hc0)
      _ = (s + c0) ^ 4 := by ring
  exact hstep.trans hpow

/-- Track 4's sharp diameter cut (`K = 29`): for four unit-sphere vertices with longest
squared edge `L = sqDist a b ∈ (0, 4)`, `29 · √(4 - L) · tetScore a b c d ≤ √L`. -/
theorem tetScore_le_sharp_diameter {a b c d : Vec3}
    (ha : a.normSq = 1) (hb : b.normSq = 1) (hc : c.normSq = 1) (hd : d.normSq = 1)
    (hL : 0 < sqDist a b) (hL4 : sqDist a b < 4)
    (hca : sqDist a c ≤ sqDist a b) (hcb : sqDist b c ≤ sqDist a b)
    (hda : sqDist a d ≤ sqDist a b) (hdb : sqDist b d ≤ sqDist a b) :
    29 * Real.sqrt (4 - sqDist a b) * tetScore a b c d ≤ Real.sqrt (sqDist a b) := by
  let L := sqDist a b
  let M := Real.sqrt (4 - L)
  let s := faceDoubleArea a b c + faceDoubleArea a b d
  let A := tetDoubleArea a b c d
  let D := tetDet a b c d
  have hL0 : 0 < L := hL
  have hM : 0 < M := Real.sqrt_pos.2 (sub_pos.2 hL4)
  have hM2 : M ^ 2 = 4 - L := Real.sq_sqrt (sub_pos.2 hL4).le
  have hs : 0 ≤ s := add_nonneg (faceDoubleArea_nonneg _ _ _) (faceDoubleArea_nonneg _ _ _)
  have hA : 0 ≤ A := tetDoubleArea_nonneg _ _ _ _
  have hS : 0 ≤ tetScore a b c d := tetScore_nonneg _ _ _ _
  -- Step 1: Chord-normal bound `M * |D| ≤ (L / 2) * s`, i.e., `4 * M² * D² ≤ L² * s²`:
  have hchord : 4 * M ^ 2 * D ^ 2 ≤ L ^ 2 * s ^ 2 := by
    let n : Vec3 := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩
    have hn2 : n.normSq = 4 - L := by
      simp only [n, L, sqDist, Vec3.normSq, sub_x, sub_y, sub_z] at ha hb ⊢
      nlinarith only [ha, hb]
    have hnp : n.dot (b - a) = 0 := by
      simp only [n, Vec3.dot, Vec3.normSq, sub_x, sub_y, sub_z] at ha hb ⊢
      nlinarith only [ha, hb]
    have hndot (x : Vec3) (hx : x.normSq = 1) (hxa : sqDist a x ≤ L) (hxb : sqDist b x ≤ L) :
        |n.dot (x - a)| ≤ L / 2 := by
      have hid : n.dot (x - a) = (L - sqDist a x - sqDist b x) / 2 := by
        simp only [n, L, sqDist, Vec3.dot, Vec3.normSq, sub_x, sub_y, sub_z] at ha hx ⊢
        nlinarith only [ha, hx]
      rw [hid, abs_le]
      have h1 : 0 ≤ sqDist a x := normSq_nonneg (x - a)
      have h2 : 0 ≤ sqDist b x := normSq_nonneg (x - b)
      exact ⟨by linarith only [hxa, hxb], by linarith only [h1, h2]⟩
    have hnc := hndot c hc hca hcb
    have hnd := hndot d hd hda hdb
    have hdet_res : n.normSq * D =
        -n.dot (c - a) * det3 (b - a) (d - a) n + n.dot (d - a) * det3 (b - a) (c - a) n := by
      have hid : n.normSq * det3 (b - a) (c - a) (d - a) =
          n.dot (b - a) * det3 n (c - a) (d - a) -
          n.dot (c - a) * det3 (b - a) (d - a) n +
          n.dot (d - a) * det3 (b - a) (c - a) n := by
        simp only [Vec3.normSq, Vec3.dot, det3]; ring
      rw [hnp, zero_mul, zero_sub] at hid
      simpa only [D, tetDet, neg_mul] using hid
    have hdet_le (x : Vec3) : |det3 (b - a) (x - a) n| ≤ M * faceDoubleArea a b x := by
      have hdot : det3 (b - a) (x - a) n = ((b - a).cross (x - a)).dot n := by
        simp only [det3, Vec3.cross, Vec3.dot]; ring
      have hcr := normSq_nonneg (((b - a).cross (x - a)).cross n)
      rw [cross_normSq, ← hdot] at hcr
      apply (pow_le_pow_iff_left₀ (abs_nonneg _) (mul_nonneg hM.le (faceDoubleArea_nonneg _ _ _))
        (by decide : (2 : ℕ) ≠ 0)).1
      unfold faceDoubleArea
      rw [sq_abs, mul_pow, hM2, ← hn2, Real.sq_sqrt (normSq_nonneg _)]
      linarith only [hcr]
    have habs : M ^ 2 * |D| ≤ (L / 2) * (M * s) := by
      have h1 : M ^ 2 * |D| = |n.normSq * D| := by
        rw [abs_mul, hn2, ← hM2, abs_of_nonneg (sq_nonneg M)]
      rw [h1, hdet_res]
      calc
        |-n.dot (c - a) * det3 (b - a) (d - a) n + n.dot (d - a) * det3 (b - a) (c - a) n|
          ≤ |-n.dot (c - a) * det3 (b - a) (d - a) n| +
            |n.dot (d - a) * det3 (b - a) (c - a) n| := abs_add_le _ _
        _ = |n.dot (c - a)| * |det3 (b - a) (d - a) n| +
            |n.dot (d - a)| * |det3 (b - a) (c - a) n| := by rw [abs_mul, abs_neg, abs_mul]
        _ ≤ (L / 2) * (M * faceDoubleArea a b d) + (L / 2) * (M * faceDoubleArea a b c) :=
            add_le_add (mul_le_mul hnc (hdet_le d) (abs_nonneg _) (by positivity))
              (mul_le_mul hnd (hdet_le c) (abs_nonneg _) (by positivity))
        _ = (L / 2) * (M * s) := by dsimp [s]; ring
    have hMD : 2 * M * |D| ≤ L * s := by
      apply le_of_mul_le_mul_left _ hM
      linarith only [habs]
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * M * |D|) hMD 2
    rw [mul_pow, mul_pow, sq_abs] at hsq
    linarith only [hsq]
  -- Step 2: Combine with Heron bound and positive-integer SOS
  -- `8192(s+c0)^5 - 430592 c0^2(s-c0)s^2 ≥ 0`:
  obtain ⟨c0, hc0, hcs, hsum, hheron⟩ := heron_edge_normal_bound a b c d
  have hpoly : 430592 * c0 ^ 2 * (s - c0) * s ^ 2 ≤ 8192 * (s + c0) ^ 5 := by
    have hid : 8192 * (s + c0) ^ 5 - 430592 * c0 ^ 2 * (s - c0) * s ^ 2 =
        (8 * c0 - 3 * s) ^ 2 *
          (128 * c0 ^ 3 + 736 * c0 ^ 2 * s + 8542 * c0 * s ^ 2 + 855 * s ^ 3) +
        5122 * c0 * s ^ 4 + 497 * s ^ 5 := by ring
    have hrhs : 0 ≤ (8 * c0 - 3 * s) ^ 2 *
          (128 * c0 ^ 3 + 736 * c0 ^ 2 * s + 8542 * c0 * s ^ 2 + 855 * s ^ 3) +
        5122 * c0 * s ^ 4 + 497 * s ^ 5 := by positivity
    linarith only [hid, hrhs]
  -- Multiply hchord and hheron: 16 L M² D⁴ ≤ L² s² ((s² - c0²) c0²)
  have hprod : 16 * L * M ^ 2 * D ^ 4 ≤ L ^ 2 * s ^ 2 * ((s ^ 2 - c0 ^ 2) * c0 ^ 2) := by
    calc
      16 * L * M ^ 2 * D ^ 4
        = (4 * M ^ 2 * D ^ 2) * (4 * L * D ^ 2) := by ring
      _ ≤ (L ^ 2 * s ^ 2) * ((s ^ 2 - c0 ^ 2) * c0 ^ 2) :=
          mul_le_mul hchord hheron (by positivity) (by positivity)
  have h841 : 841 * M ^ 2 * D ^ 4 ≤ L * A ^ 6 := by
    have hA6 : (s + c0) ^ 6 ≤ A ^ 6 := pow_le_pow_left₀ (add_nonneg hs hc0) hsum 6
    have hmulL : 8192 * L * (841 * M ^ 2 * D ^ 4) ≤ 8192 * L * (L * A ^ 6) := by
      calc
        8192 * L * (841 * M ^ 2 * D ^ 4)
          = 430592 * (16 * L * M ^ 2 * D ^ 4) := by ring
        _ ≤ 430592 * (L ^ 2 * s ^ 2 * ((s ^ 2 - c0 ^ 2) * c0 ^ 2)) :=
            mul_le_mul_of_nonneg_left hprod (by norm_num)
        _ = L ^ 2 * (s + c0) * (430592 * c0 ^ 2 * (s - c0) * s ^ 2) := by ring
        _ ≤ L ^ 2 * (s + c0) * (8192 * (s + c0) ^ 5) :=
            mul_le_mul_of_nonneg_left hpoly (by positivity)
        _ = 8192 * L ^ 2 * (s + c0) ^ 6 := by ring
        _ ≤ 8192 * L ^ 2 * A ^ 6 := mul_le_mul_of_nonneg_left hA6 (by positivity)
        _ = 8192 * L * (L * A ^ 6) := by ring
    exact le_of_mul_le_mul_left hmulL (by positivity)
  -- Conclude `29 * M * tetScore ≤ √L` by squaring!
  apply (pow_le_pow_iff_left₀ (by positivity : 0 ≤ 29 * M * tetScore a b c d)
    (Real.sqrt_nonneg L) (by decide : (2 : ℕ) ≠ 0)).1
  rw [Real.sq_sqrt hL0.le]
  rcases hA.eq_or_lt with hzero | hApos
  · have hsc0 : tetScore a b c d = 0 := by change D ^ 2 / A ^ 3 = 0; rw [← hzero]; simp
    rw [hsc0, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact hL0.le
  · have hgoal : (29 * M * (D ^ 2 / A ^ 3)) ^ 2 = (841 * M ^ 2 * D ^ 4) / A ^ 6 := by ring
    change (29 * M * (D ^ 2 / A ^ 3)) ^ 2 ≤ L
    rw [hgoal, div_le_iff₀ (by positivity)]
    exact h841

/-! ### 3. Exact Monotone Endpoint Taylor Remainder Lemmas (`K = 2, 3`) -/

/-- Degree-2 Taylor polynomial of `Real.sqrt` centered at `m > 0`. -/
noncomputable def sqrtT2 (m t : ℝ) : ℝ :=
  let s := Real.sqrt m
  s + (t - m) / (2 * s) - (t - m) ^ 2 / (8 * s * m)

/-- Degree-3 Taylor polynomial of `Real.sqrt` centered at `m > 0`. -/
noncomputable def sqrtT3 (m t : ℝ) : ℝ :=
  let s := Real.sqrt m
  s + (t - m) / (2 * s) - (t - m) ^ 2 / (8 * s * m) + (t - m) ^ 3 / (16 * s * m ^ 2)

/-- Degree-2 Taylor polynomial of `t⁻¹` centered at `m`. -/
noncomputable def invT2 (m t : ℝ) : ℝ :=
  m⁻¹ - (t - m) / m ^ 2 + (t - m) ^ 2 / m ^ 3

/-- Degree-3 Taylor polynomial of `t⁻¹` centered at `m`. -/
noncomputable def invT3 (m t : ℝ) : ℝ :=
  m⁻¹ - (t - m) / m ^ 2 + (t - m) ^ 2 / m ^ 3 - (t - m) ^ 3 / m ^ 4

/-- Degree-2 Taylor polynomial of `(t⁻¹)^3` centered at `m`. -/
noncomputable def invCubeT2 (m t : ℝ) : ℝ :=
  m⁻¹ ^ 3 - 3 * (t - m) / m ^ 4 + 6 * (t - m) ^ 2 / m ^ 5

/-- Degree-3 Taylor polynomial of `(t⁻¹)^3` centered at `m`. -/
noncomputable def invCubeT3 (m t : ℝ) : ℝ :=
  m⁻¹ ^ 3 - 3 * (t - m) / m ^ 4 + 6 * (t - m) ^ 2 / m ^ 5 - 10 * (t - m) ^ 3 / m ^ 6

private lemma sqrt_sub_sqrtT2_eq {m t : ℝ} (hm : 0 < m) (ht : 0 ≤ t) :
    Real.sqrt t - sqrtT2 m t =
      (Real.sqrt t - Real.sqrt m) ^ 3 * (Real.sqrt t + 3 * Real.sqrt m) /
        (8 * Real.sqrt m ^ 3) := by
  let sm := Real.sqrt m
  let st := Real.sqrt t
  have hsm : 0 < sm := Real.sqrt_pos.2 hm
  have hsm2 : sm ^ 2 = m := Real.sq_sqrt hm.le
  have hst2 : st ^ 2 = t := Real.sq_sqrt ht
  dsimp [sqrtT2]
  change st - (sm + (t - m) / (2 * sm) - (t - m) ^ 2 / (8 * sm * m)) =
    (st - sm) ^ 3 * (st + 3 * sm) / (8 * sm ^ 3)
  rw [← hsm2, ← hst2]
  field_simp [hsm.ne']
  ring

private lemma sqrt_sub_sqrtT3_eq {m t : ℝ} (hm : 0 < m) (ht : 0 ≤ t) :
    Real.sqrt t - sqrtT3 m t =
      -((Real.sqrt t - Real.sqrt m) ^ 4 *
        (Real.sqrt t ^ 2 + 4 * Real.sqrt t * Real.sqrt m + 5 * Real.sqrt m ^ 2)) /
        (16 * Real.sqrt m ^ 5) := by
  let sm := Real.sqrt m
  let st := Real.sqrt t
  have hsm : 0 < sm := Real.sqrt_pos.2 hm
  have hsm2 : sm ^ 2 = m := Real.sq_sqrt hm.le
  have hst2 : st ^ 2 = t := Real.sq_sqrt ht
  dsimp [sqrtT3]
  change st - (sm + (t - m) / (2 * sm) - (t - m) ^ 2 / (8 * sm * m) +
    (t - m) ^ 3 / (16 * sm * m ^ 2)) =
    -((st - sm) ^ 4 * (st ^ 2 + 4 * st * sm + 5 * sm ^ 2)) / (16 * sm ^ 5)
  rw [← hsm2, ← hst2]
  field_simp [hsm.ne']
  ring

/-- Exact monotone endpoint bounds for the `K = 2` Taylor remainder of `Real.sqrt` on `[a, b]`
(valid down to `a = 0`): `r₂(a) ≤ r₂(t) ≤ r₂(b)`. -/
theorem sqrt_sub_sqrtT2_bounds {a b m t : ℝ}
    (ha : 0 ≤ a) (hm : 0 < m) (ham : a ≤ m) (hmb : m ≤ b) (hat : a ≤ t) (htb : t ≤ b) :
    Real.sqrt a - sqrtT2 m a ≤ Real.sqrt t - sqrtT2 m t ∧
    Real.sqrt t - sqrtT2 m t ≤ Real.sqrt b - sqrtT2 m b := by
  have ht : 0 ≤ t := ha.trans hat
  have hb : 0 ≤ b := ht.trans htb
  rw [sqrt_sub_sqrtT2_eq hm ha, sqrt_sub_sqrtT2_eq hm ht, sqrt_sub_sqrtT2_eq hm hb]
  let sm := Real.sqrt m; let sa := Real.sqrt a; let st := Real.sqrt t; let sb := Real.sqrt b
  have hsm : 0 < sm := Real.sqrt_pos.2 hm
  have hsa : 0 ≤ sa := Real.sqrt_nonneg a
  have hst : 0 ≤ st := Real.sqrt_nonneg t
  have hsb : 0 ≤ sb := Real.sqrt_nonneg b
  have hs_am : sa ≤ sm := Real.sqrt_le_sqrt ham
  have hs_mb : sm ≤ sb := Real.sqrt_le_sqrt hmb
  have hs_at : sa ≤ st := Real.sqrt_le_sqrt hat
  have hs_tb : st ≤ sb := Real.sqrt_le_sqrt htb
  have hden : 0 < 8 * sm ^ 3 := by positivity
  -- Helper: `d ↦ d^3 * (4*sm - d)` is increasing on `[0, sm]`.
  have hmono_left {d1 d2 : ℝ} (h0 : 0 ≤ d1) (h12 : d1 ≤ d2) (h2m : d2 ≤ sm) :
      d1 ^ 3 * (4 * sm - d1) ≤ d2 ^ 3 * (4 * sm - d2) := by
    have hid : d2 ^ 3 * (4 * sm - d2) - d1 ^ 3 * (4 * sm - d1) =
        (d2 - d1) * ((4 * sm - d2) * d2 ^ 2 + (3 * sm - d2) * d1 * d2 +
          (sm - d1) * d1 * d2 + (4 * sm - d1) * d1 ^ 2) := by ring
    have hge : 0 ≤ (d2 - d1) * ((4 * sm - d2) * d2 ^ 2 + (3 * sm - d2) * d1 * d2 +
        (sm - d1) * d1 * d2 + (4 * sm - d1) * d1 ^ 2) := by
      have h1 : 0 ≤ d2 - d1 := by linarith only [h12]
      have h2 : 0 ≤ 4 * sm - d2 := by linarith only [h2m, hsm]
      have h3 : 0 ≤ 3 * sm - d2 := by linarith only [h2m, hsm]
      have h4 : 0 ≤ sm - d1 := by linarith only [h12, h2m]
      have h5 : 0 ≤ 4 * sm - d1 := by linarith only [h12, h2m, hsm]
      have hd2 : 0 ≤ d2 := h0.trans h12
      positivity
    linarith only [hid, hge]
  have hnum_a_le_0 : (sa - sm) ^ 3 * (sa + 3 * sm) ≤ 0 := by
    have h1 : (sa - sm) ^ 3 ≤ 0 := by nlinarith only [hs_am, sq_nonneg (sa - sm)]
    exact mul_nonpos_of_nonpos_of_nonneg h1 (by linarith only [hsa, hsm])
  have hnum_0_le_b : 0 ≤ (sb - sm) ^ 3 * (sb + 3 * sm) := by
    have h1 : 0 ≤ (sb - sm) ^ 3 := pow_nonneg (sub_nonneg.mpr hs_mb) 3
    exact mul_nonneg h1 (by linarith only [hsb, hsm])
  constructor <;> apply div_le_div_of_nonneg_right _ hden.le
  · by_cases htm : st ≤ sm
    · have h := hmono_left (d1 := sm - st) (d2 := sm - sa)
        (sub_nonneg.mpr htm) (by linarith only [hs_at]) (by linarith only [hsa])
      have hl : (st - sm) ^ 3 * (st + 3 * sm) = -((sm - st) ^ 3 * (4 * sm - (sm - st))) := by ring
      have ha' : (sa - sm) ^ 3 * (sa + 3 * sm) = -((sm - sa) ^ 3 * (4 * sm - (sm - sa))) := by ring
      linarith only [h, hl, ha']
    · have hge : sm ≤ st := le_of_not_ge htm
      have hpos : 0 ≤ (st - sm) ^ 3 * (st + 3 * sm) :=
        mul_nonneg (pow_nonneg (sub_nonneg.mpr hge) 3) (by linarith only [hst, hsm])
      linarith only [hnum_a_le_0, hpos]
  · by_cases htm : st ≤ sm
    · have hneg : (st - sm) ^ 3 * (st + 3 * sm) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by nlinarith only [htm, sq_nonneg (st - sm)])
          (by linarith only [hst, hsm])
      linarith only [hneg, hnum_0_le_b]
    · have hge : sm ≤ st := le_of_not_ge htm
      exact mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hge) (by linarith only [hs_tb]) 3)
        (by linarith only [hs_tb]) (by linarith only [hst, hsm]) (by positivity)

/-- Exact monotone endpoint bounds for the `K = 3` Taylor remainder of `Real.sqrt` on `[a, b]`
(valid down to `a = 0`): `min (r₃(a)) (r₃(b)) ≤ r₃(t) ≤ 0`. -/
theorem sqrt_sub_sqrtT3_bounds {a b m t : ℝ}
    (ha : 0 ≤ a) (hm : 0 < m) (ham : a ≤ m) (hmb : m ≤ b) (hat : a ≤ t) (htb : t ≤ b) :
    min (Real.sqrt a - sqrtT3 m a) (Real.sqrt b - sqrtT3 m b) ≤ Real.sqrt t - sqrtT3 m t ∧
    Real.sqrt t - sqrtT3 m t ≤ 0 := by
  have ht : 0 ≤ t := ha.trans hat
  have hb : 0 ≤ b := ht.trans htb
  rw [sqrt_sub_sqrtT3_eq hm ha, sqrt_sub_sqrtT3_eq hm ht, sqrt_sub_sqrtT3_eq hm hb]
  let sm := Real.sqrt m; let sa := Real.sqrt a; let st := Real.sqrt t; let sb := Real.sqrt b
  have hsm : 0 < sm := Real.sqrt_pos.2 hm
  have hsa : 0 ≤ sa := Real.sqrt_nonneg a
  have hst : 0 ≤ st := Real.sqrt_nonneg t
  have hsb : 0 ≤ sb := Real.sqrt_nonneg b
  have hs_am : sa ≤ sm := Real.sqrt_le_sqrt ham
  have hs_mb : sm ≤ sb := Real.sqrt_le_sqrt hmb
  have hs_at : sa ≤ st := Real.sqrt_le_sqrt hat
  have hs_tb : st ≤ sb := Real.sqrt_le_sqrt htb
  have hden : 0 < 16 * sm ^ 5 := by positivity
  refine ⟨?_, ?_⟩
  · by_cases htm : st ≤ sm
    · refine (min_le_left _ _).trans ?_
      apply div_le_div_of_nonneg_right _ hden.le
      -- Write `p = sm - st ≥ 0`, `q = st - sa ≥ 0`, `r = sa ≥ 0` (so `sm = p + q + r`)!
      let p := sm - st
      let q := st - sa
      let r := sa
      have hp : 0 ≤ p := sub_nonneg.mpr htm
      have hq : 0 ≤ q := sub_nonneg.mpr hs_at
      have hr : 0 ≤ r := hsa
      have hid :
          (sa - sm) ^ 4 * (sa ^ 2 + 4 * sa * sm + 5 * sm ^ 2) -
          (st - sm) ^ 4 * (st ^ 2 + 4 * st * sm + 5 * sm ^ 2) =
          q * (16 * p ^ 5 + 65 * p ^ 4 * q + 50 * p ^ 4 * r + 100 * p ^ 3 * q ^ 2 +
            140 * p ^ 3 * q * r + 40 * p ^ 3 * r ^ 2 + 75 * p ^ 2 * q ^ 3 +
            140 * p ^ 2 * q ^ 2 * r + 60 * p ^ 2 * q * r ^ 2 + 30 * p * q ^ 4 +
            70 * p * q ^ 3 * r + 40 * p * q ^ 2 * r ^ 2 + 5 * q ^ 5 +
            14 * q ^ 4 * r + 10 * q ^ 3 * r ^ 2) := by
        dsimp [p, q, r]; ring
      have hge : 0 ≤ q * (16 * p ^ 5 + 65 * p ^ 4 * q + 50 * p ^ 4 * r + 100 * p ^ 3 * q ^ 2 +
            140 * p ^ 3 * q * r + 40 * p ^ 3 * r ^ 2 + 75 * p ^ 2 * q ^ 3 +
            140 * p ^ 2 * q ^ 2 * r + 60 * p ^ 2 * q * r ^ 2 + 30 * p * q ^ 4 +
            70 * p * q ^ 3 * r + 40 * p * q ^ 2 * r ^ 2 + 5 * q ^ 5 +
            14 * q ^ 4 * r + 10 * q ^ 3 * r ^ 2) := by positivity
      linarith only [hid, hge]
    · refine (min_le_right _ _).trans ?_
      apply div_le_div_of_nonneg_right _ hden.le
      have hge : sm ≤ st := le_of_not_ge htm
      have h4 : (st - sm) ^ 4 ≤ (sb - sm) ^ 4 :=
        pow_le_pow_left₀ (sub_nonneg.mpr hge) (by linarith only [hs_tb]) 4
      have hq : st ^ 2 + 4 * st * sm + 5 * sm ^ 2 ≤ sb ^ 2 + 4 * sb * sm + 5 * sm ^ 2 := by
        nlinarith only [hs_tb, hst, hsb, hsm]
      have hmul := mul_le_mul h4 hq (by positivity) (by positivity)
      linarith only [hmul]
  · apply div_nonpos_of_nonpos_of_nonneg _ hden.le
    have hnn : 0 ≤ (st - sm) ^ 4 * (st ^ 2 + 4 * st * sm + 5 * sm ^ 2) := by positivity
    linarith only [hnn]

private lemma inv_sub_invT2_eq {m t : ℝ} (hm : m ≠ 0) (ht : t ≠ 0) :
    t⁻¹ - invT2 m t = -((t - m) ^ 3 / (m ^ 3 * t)) := by
  dsimp [invT2]
  field_simp [hm, ht]
  ring

private lemma inv_sub_invT3_eq {m t : ℝ} (hm : m ≠ 0) (ht : t ≠ 0) :
    t⁻¹ - invT3 m t = (t - m) ^ 4 / (m ^ 4 * t) := by
  dsimp [invT3]
  field_simp [hm, ht]
  ring

/-- Exact monotone endpoint bounds for the `K = 2` Taylor remainder of `t⁻¹` on `[a, b]`
(`0 < a ≤ m ≤ b`): `r₂(b) ≤ r₂(t) ≤ r₂(a)`. -/
theorem inv_sub_invT2_bounds {a b m t : ℝ}
    (ha : 0 < a) (ham : a ≤ m) (hmb : m ≤ b) (hat : a ≤ t) (htb : t ≤ b) :
    b⁻¹ - invT2 m b ≤ t⁻¹ - invT2 m t ∧ t⁻¹ - invT2 m t ≤ a⁻¹ - invT2 m a := by
  have hm : 0 < m := lt_of_lt_of_le ha ham
  have ht : 0 < t := lt_of_lt_of_le ha hat
  have hb : 0 < b := lt_of_lt_of_le ht htb
  rw [inv_sub_invT2_eq hm.ne' hb.ne', inv_sub_invT2_eq hm.ne' ht.ne',
    inv_sub_invT2_eq hm.ne' ha.ne']
  have hb_neg : -((b - m) ^ 3 / (m ^ 3 * b)) ≤ 0 := by
    have : 0 ≤ (b - m) ^ 3 / (m ^ 3 * b) :=
      div_nonneg (pow_nonneg (sub_nonneg.mpr hmb) 3) (by positivity)
    linarith only [this]
  have ha_pos : 0 ≤ -((a - m) ^ 3 / (m ^ 3 * a)) := by
    have heq : -((a - m) ^ 3 / (m ^ 3 * a)) = (m - a) ^ 3 / (m ^ 3 * a) := by ring
    rw [heq]; exact div_nonneg (pow_nonneg (sub_nonneg.mpr ham) 3) (by positivity)
  constructor
  · by_cases htm : t ≤ m
    · have ht_pos : 0 ≤ -((t - m) ^ 3 / (m ^ 3 * t)) := by
        have heq : -((t - m) ^ 3 / (m ^ 3 * t)) = (m - t) ^ 3 / (m ^ 3 * t) := by ring
        rw [heq]; exact div_nonneg (pow_nonneg (sub_nonneg.mpr htm) 3) (by positivity)
      linarith only [hb_neg, ht_pos]
    · have hge : m ≤ t := le_of_not_ge htm
      have hle : (t - m) ^ 3 / (m ^ 3 * t) ≤ (b - m) ^ 3 / (m ^ 3 * b) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        let x := t - m; let y := b - m
        have hx : 0 ≤ x := sub_nonneg.mpr hge
        have hxy : x ≤ y := by dsimp [x, y]; linarith only [htb]
        have hy : 0 ≤ y := hx.trans hxy
        have hid : (b - m) ^ 3 * (m ^ 3 * t) - (t - m) ^ 3 * (m ^ 3 * b) =
            m ^ 3 * (y - x) * (m * (y ^ 2 + y * x + x ^ 2) + x * y * (y + x)) := by
          dsimp [x, y]; ring
        have hnn : 0 ≤ m ^ 3 * (y - x) * (m * (y ^ 2 + y * x + x ^ 2) + x * y * (y + x)) := by
          have : 0 ≤ y - x := sub_nonneg.mpr hxy
          positivity
        linarith only [hid, hnn]
      linarith only [hle]
  · by_cases htm : t ≤ m
    · have ht_eq : -((t - m) ^ 3 / (m ^ 3 * t)) = (m - t) ^ 3 / (m ^ 3 * t) := by ring
      have ha_eq : -((a - m) ^ 3 / (m ^ 3 * a)) = (m - a) ^ 3 / (m ^ 3 * a) := by ring
      rw [ht_eq, ha_eq]
      exact div_le_div₀ (pow_nonneg (sub_nonneg.mpr ham) 3)
        (pow_le_pow_left₀ (sub_nonneg.mpr htm) (by linarith only [hat]) 3)
        (by positivity) (mul_le_mul_of_nonneg_left hat (by positivity))
    · have hge : m ≤ t := le_of_not_ge htm
      have ht_neg : -((t - m) ^ 3 / (m ^ 3 * t)) ≤ 0 := by
        have : 0 ≤ (t - m) ^ 3 / (m ^ 3 * t) :=
          div_nonneg (pow_nonneg (sub_nonneg.mpr hge) 3) (by positivity)
        linarith only [this]
      linarith only [ht_neg, ha_pos]

/-- Exact monotone endpoint bounds for the `K = 3` Taylor remainder of `t⁻¹` on `[a, b]`
(`0 < a ≤ m ≤ b`): `0 ≤ r₃(t) ≤ max (r₃(a)) (r₃(b))`. -/
theorem inv_sub_invT3_bounds {a b m t : ℝ}
    (ha : 0 < a) (ham : a ≤ m) (hmb : m ≤ b) (hat : a ≤ t) (htb : t ≤ b) :
    0 ≤ t⁻¹ - invT3 m t ∧ t⁻¹ - invT3 m t ≤ max (a⁻¹ - invT3 m a) (b⁻¹ - invT3 m b) := by
  have hm : 0 < m := lt_of_lt_of_le ha ham
  have ht : 0 < t := lt_of_lt_of_le ha hat
  have hb : 0 < b := lt_of_lt_of_le ht htb
  rw [inv_sub_invT3_eq hm.ne' ht.ne', inv_sub_invT3_eq hm.ne' ha.ne',
    inv_sub_invT3_eq hm.ne' hb.ne']
  refine ⟨div_nonneg (by positivity) (by positivity), ?_⟩
  by_cases htm : t ≤ m
  · refine le_trans ?_ (le_max_left _ _)
    have ht_eq : (t - m) ^ 4 = (m - t) ^ 4 := by ring
    have ha_eq : (a - m) ^ 4 = (m - a) ^ 4 := by ring
    rw [ht_eq, ha_eq]
    exact div_le_div₀ (pow_nonneg (sub_nonneg.mpr ham) 4)
      (pow_le_pow_left₀ (sub_nonneg.mpr htm) (by linarith only [hat]) 4)
      (by positivity) (mul_le_mul_of_nonneg_left hat (by positivity))
  · refine le_trans ?_ (le_max_right _ _)
    have hge : m ≤ t := le_of_not_ge htm
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    let x := t - m; let y := b - m
    have hx : 0 ≤ x := sub_nonneg.mpr hge
    have hxy : x ≤ y := by dsimp [x, y]; linarith only [htb]
    have hy : 0 ≤ y := hx.trans hxy
    have hid : (b - m) ^ 4 * (m ^ 4 * t) - (t - m) ^ 4 * (m ^ 4 * b) =
        m ^ 4 * (y - x) * (m * (y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3) +
          x * y * (y ^ 2 + y * x + x ^ 2)) := by
      dsimp [x, y]; ring
    have hnn : 0 ≤ m ^ 4 * (y - x) * (m * (y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3) +
        x * y * (y ^ 2 + y * x + x ^ 2)) := by
      have : 0 ≤ y - x := sub_nonneg.mpr hxy
      positivity
    linarith only [hid, hnn]

private lemma invCube_sub_invCubeT2_eq {m t : ℝ} (hm : m ≠ 0) (ht : t ≠ 0) :
    t⁻¹ ^ 3 - invCubeT2 m t =
      -((t - m) ^ 3 * (m ^ 2 + 3 * m * t + 6 * t ^ 2) / (m ^ 5 * t ^ 3)) := by
  dsimp [invCubeT2]
  field_simp [hm, ht]
  ring

private lemma invCube_sub_invCubeT3_eq {m t : ℝ} (hm : m ≠ 0) (ht : t ≠ 0) :
    t⁻¹ ^ 3 - invCubeT3 m t =
      (t - m) ^ 4 * (m ^ 2 + 4 * m * t + 10 * t ^ 2) / (m ^ 6 * t ^ 3) := by
  dsimp [invCubeT3]
  field_simp [hm, ht]
  ring

/-- Exact monotone endpoint bounds for the `K = 2` Taylor remainder of `(t⁻¹)^3` on `[a, b]`
(`0 < a ≤ m ≤ b`): `r₂(b) ≤ r₂(t) ≤ r₂(a)`. -/
theorem invCube_sub_invCubeT2_bounds {a b m t : ℝ}
    (ha : 0 < a) (ham : a ≤ m) (hmb : m ≤ b) (hat : a ≤ t) (htb : t ≤ b) :
    b⁻¹ ^ 3 - invCubeT2 m b ≤ t⁻¹ ^ 3 - invCubeT2 m t ∧
    t⁻¹ ^ 3 - invCubeT2 m t ≤ a⁻¹ ^ 3 - invCubeT2 m a := by
  have hm : 0 < m := lt_of_lt_of_le ha ham
  have ht : 0 < t := lt_of_lt_of_le ha hat
  have hb : 0 < b := lt_of_lt_of_le ht htb
  rw [invCube_sub_invCubeT2_eq hm.ne' hb.ne', invCube_sub_invCubeT2_eq hm.ne' ht.ne',
    invCube_sub_invCubeT2_eq hm.ne' ha.ne']
  have hb_neg : -((b - m) ^ 3 * (m ^ 2 + 3 * m * b + 6 * b ^ 2) / (m ^ 5 * b ^ 3)) ≤ 0 := by
    have : 0 ≤ (b - m) ^ 3 * (m ^ 2 + 3 * m * b + 6 * b ^ 2) / (m ^ 5 * b ^ 3) :=
      div_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hmb) 3) (by positivity)) (by positivity)
    linarith only [this]
  have ha_pos : 0 ≤ -((a - m) ^ 3 * (m ^ 2 + 3 * m * a + 6 * a ^ 2) / (m ^ 5 * a ^ 3)) := by
    have heq : -((a - m) ^ 3 * (m ^ 2 + 3 * m * a + 6 * a ^ 2) / (m ^ 5 * a ^ 3)) =
        (m - a) ^ 3 * (m ^ 2 + 3 * m * a + 6 * a ^ 2) / (m ^ 5 * a ^ 3) := by ring
    rw [heq]
    exact div_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr ham) 3) (by positivity))
      (by positivity)
  constructor
  · by_cases htm : t ≤ m
    · have ht_pos : 0 ≤ -((t - m) ^ 3 * (m ^ 2 + 3 * m * t + 6 * t ^ 2) / (m ^ 5 * t ^ 3)) := by
        have heq : -((t - m) ^ 3 * (m ^ 2 + 3 * m * t + 6 * t ^ 2) / (m ^ 5 * t ^ 3)) =
            (m - t) ^ 3 * (m ^ 2 + 3 * m * t + 6 * t ^ 2) / (m ^ 5 * t ^ 3) := by ring
        rw [heq]
        exact div_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr htm) 3) (by positivity))
          (by positivity)
      linarith only [hb_neg, ht_pos]
    · have hge : m ≤ t := le_of_not_ge htm
      -- For `m ≤ t ≤ b`: rewrite each term as increasing products of `(1 - m/x)` and `(x - m)`!
      have hdecomp (x : ℝ) (hx : x ≠ 0) :
          (x - m) ^ 3 * (m ^ 2 + 3 * m * x + 6 * x ^ 2) / (m ^ 5 * x ^ 3) =
            (m ^ 2 * (1 - m / x) ^ 3 + 3 * m * (1 - m / x) ^ 2 * (x - m) +
              6 * (1 - m / x) * (x - m) ^ 2) / m ^ 5 := by
        field_simp [hm.ne', hx]
      have hratio : 1 - m / t ≤ 1 - m / b := by
        have : m / b ≤ m / t := div_le_div_of_nonneg_left hm.le ht htb
        linarith only [this]
      have hrt : 0 ≤ 1 - m / t := by
        have : m / t ≤ 1 := (div_le_one ht).mpr hge
        linarith only [this]
      have hrb : 0 ≤ 1 - m / b := hrt.trans hratio
      have hdm : t - m ≤ b - m := by linarith only [htb]
      have hdt : 0 ≤ t - m := sub_nonneg.mpr hge
      have hle : (t - m) ^ 3 * (m ^ 2 + 3 * m * t + 6 * t ^ 2) / (m ^ 5 * t ^ 3) ≤
          (b - m) ^ 3 * (m ^ 2 + 3 * m * b + 6 * b ^ 2) / (m ^ 5 * b ^ 3) := by
        rw [hdecomp t ht.ne', hdecomp b hb.ne']
        apply div_le_div_of_nonneg_right _ (by positivity)
        have h1 : m ^ 2 * (1 - m / t) ^ 3 ≤ m ^ 2 * (1 - m / b) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrt hratio 3) (by positivity)
        have h2 : 3 * m * (1 - m / t) ^ 2 * (t - m) ≤ 3 * m * (1 - m / b) ^ 2 * (b - m) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrt hratio 2) (by positivity))
            hdm hdt (by positivity)
        have h3 : 6 * (1 - m / t) * (t - m) ^ 2 ≤ 6 * (1 - m / b) * (b - m) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hratio (by norm_num))
            (pow_le_pow_left₀ hdt hdm 2) (by positivity) (by positivity)
        linarith only [h1, h2, h3]
      linarith only [hle]
  · by_cases htm : t ≤ m
    · -- For `0 < a ≤ t ≤ m`: every term in `(m-x)^3 * (m^2/x^3 + 3m/x^2 + 6/x) / m^5` decreases!
      have hdecomp (x : ℝ) (hx : x ≠ 0) :
          -((x - m) ^ 3 * (m ^ 2 + 3 * m * x + 6 * x ^ 2) / (m ^ 5 * x ^ 3)) =
            (m - x) ^ 3 * (m ^ 2 / x ^ 3 + 3 * m / x ^ 2 + 6 / x) / m ^ 5 := by
        field_simp [hm.ne', hx]; ring
      rw [hdecomp t ht.ne', hdecomp a ha.ne']
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h1 : (m - t) ^ 3 ≤ (m - a) ^ 3 :=
        pow_le_pow_left₀ (sub_nonneg.mpr htm) (by linarith only [hat]) 3
      have h2 : m ^ 2 / t ^ 3 + 3 * m / t ^ 2 + 6 / t ≤
          m ^ 2 / a ^ 3 + 3 * m / a ^ 2 + 6 / a := by
        have ha1 : m ^ 2 / t ^ 3 ≤ m ^ 2 / a ^ 3 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ ha.le hat 3)
        have ha2 : 3 * m / t ^ 2 ≤ 3 * m / a ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ ha.le hat 2)
        have ha3 : 6 / t ≤ 6 / a := div_le_div_of_nonneg_left (by norm_num) ha hat
        linarith only [ha1, ha2, ha3]
      exact mul_le_mul h1 h2 (by positivity) (pow_nonneg (sub_nonneg.mpr ham) 3)
    · have hge : m ≤ t := le_of_not_ge htm
      have ht_neg : -((t - m) ^ 3 * (m ^ 2 + 3 * m * t + 6 * t ^ 2) / (m ^ 5 * t ^ 3)) ≤ 0 := by
        have : 0 ≤ (t - m) ^ 3 * (m ^ 2 + 3 * m * t + 6 * t ^ 2) / (m ^ 5 * t ^ 3) :=
          div_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hge) 3) (by positivity))
            (by positivity)
        linarith only [this]
      linarith only [ht_neg, ha_pos]

/-- Exact monotone endpoint bounds for the `K = 3` Taylor remainder of `(t⁻¹)^3` on `[a, b]`
(`0 < a ≤ m ≤ b`): `0 ≤ r₃(t) ≤ max (r₃(a)) (r₃(b))`. -/
theorem invCube_sub_invCubeT3_bounds {a b m t : ℝ}
    (ha : 0 < a) (ham : a ≤ m) (_hmb : m ≤ b) (hat : a ≤ t) (htb : t ≤ b) :
    0 ≤ t⁻¹ ^ 3 - invCubeT3 m t ∧
    t⁻¹ ^ 3 - invCubeT3 m t ≤ max (a⁻¹ ^ 3 - invCubeT3 m a) (b⁻¹ ^ 3 - invCubeT3 m b) := by
  have hm : 0 < m := lt_of_lt_of_le ha ham
  have ht : 0 < t := lt_of_lt_of_le ha hat
  have hb : 0 < b := lt_of_lt_of_le ht htb
  rw [invCube_sub_invCubeT3_eq hm.ne' ht.ne', invCube_sub_invCubeT3_eq hm.ne' ha.ne',
    invCube_sub_invCubeT3_eq hm.ne' hb.ne']
  refine ⟨div_nonneg (by positivity) (by positivity), ?_⟩
  by_cases htm : t ≤ m
  · refine le_trans ?_ (le_max_left _ _)
    have hdecomp (x : ℝ) (hx : x ≠ 0) :
        (x - m) ^ 4 * (m ^ 2 + 4 * m * x + 10 * x ^ 2) / (m ^ 6 * x ^ 3) =
          (m - x) ^ 4 * (m ^ 2 / x ^ 3 + 4 * m / x ^ 2 + 10 / x) / m ^ 6 := by
      field_simp [hm.ne', hx]; ring
    rw [hdecomp t ht.ne', hdecomp a ha.ne']
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h1 : (m - t) ^ 4 ≤ (m - a) ^ 4 :=
      pow_le_pow_left₀ (sub_nonneg.mpr htm) (by linarith only [hat]) 4
    have h2 : m ^ 2 / t ^ 3 + 4 * m / t ^ 2 + 10 / t ≤
        m ^ 2 / a ^ 3 + 4 * m / a ^ 2 + 10 / a := by
      have ha1 : m ^ 2 / t ^ 3 ≤ m ^ 2 / a ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ ha.le hat 3)
      have ha2 : 4 * m / t ^ 2 ≤ 4 * m / a ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ ha.le hat 2)
      have ha3 : 10 / t ≤ 10 / a := div_le_div_of_nonneg_left (by norm_num) ha hat
      linarith only [ha1, ha2, ha3]
    exact mul_le_mul h1 h2 (by positivity) (pow_nonneg (sub_nonneg.mpr ham) 4)
  · refine le_trans ?_ (le_max_right _ _)
    have hge : m ≤ t := le_of_not_ge htm
    have hdecomp (x : ℝ) (hx : x ≠ 0) :
        (x - m) ^ 4 * (m ^ 2 + 4 * m * x + 10 * x ^ 2) / (m ^ 6 * x ^ 3) =
          (m ^ 2 * (1 - m / x) ^ 3 * (x - m) + 4 * m * (1 - m / x) ^ 2 * (x - m) ^ 2 +
            10 * (1 - m / x) * (x - m) ^ 3) / m ^ 6 := by
      field_simp [hm.ne', hx]
    rw [hdecomp t ht.ne', hdecomp b hb.ne']
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hratio : 1 - m / t ≤ 1 - m / b := by
      have : m / b ≤ m / t := div_le_div_of_nonneg_left hm.le ht htb
      linarith only [this]
    have hrt : 0 ≤ 1 - m / t := by
      have : m / t ≤ 1 := (div_le_one ht).mpr hge
      linarith only [this]
    have hrb : 0 ≤ 1 - m / b := hrt.trans hratio
    have hdm : t - m ≤ b - m := by linarith only [htb]
    have hdt : 0 ≤ t - m := sub_nonneg.mpr hge
    have h1 : m ^ 2 * (1 - m / t) ^ 3 * (t - m) ≤ m ^ 2 * (1 - m / b) ^ 3 * (b - m) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrt hratio 3) (by positivity))
        hdm hdt (by positivity)
    have h2 : 4 * m * (1 - m / t) ^ 2 * (t - m) ^ 2 ≤ 4 * m * (1 - m / b) ^ 2 * (b - m) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrt hratio 2) (by positivity))
        (pow_le_pow_left₀ hdt hdm 2) (by positivity) (by positivity)
    have h3 : 10 * (1 - m / t) * (t - m) ^ 3 ≤ 10 * (1 - m / b) * (b - m) ^ 3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hratio (by norm_num))
        (pow_le_pow_left₀ hdt hdm 3) (by positivity) (by positivity)
    linarith only [h1, h2, h3]

/-! ### 4. Helper Bounds (`tetScore ≤ N / (108 L)`, `sqrt_ge_secant`) and `K = 100` Diameter Cut -/

/-- Immediate corollary of `one_hundred_eight_edge_det_sq_le_area_pow_four`:
for any positive squared edge `L_{ab} > 0`, `tetScore a b c d ≤ N / (108 · L_{ab})`. -/
theorem tetScore_le_area_div_108_edgeSq {a b c d : Vec3} (hL : 0 < sqDist a b) :
    tetScore a b c d ≤ tetDoubleArea a b c d / (108 * sqDist a b) := by
  have h108 := one_hundred_eight_edge_det_sq_le_area_pow_four a b c d
  have hA : 0 ≤ tetDoubleArea a b c d := tetDoubleArea_nonneg a b c d
  change tetDet a b c d ^ 2 / tetDoubleArea a b c d ^ 3 ≤ _
  rcases hA.eq_or_lt with hzero | hApos
  · rw [← hzero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, zero_div, le_refl]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      tetDet a b c d ^ 2 * (108 * sqDist a b)
        = 108 * sqDist a b * tetDet a b c d ^ 2 := by ring
      _ ≤ tetDoubleArea a b c d ^ 4 := h108
      _ = tetDoubleArea a b c d * tetDoubleArea a b c d ^ 3 := by ring

/-- Concavity secant lower bound for `Real.sqrt` on `[a, b]` (`0 ≤ a ≤ t ≤ b`). -/
theorem sqrt_ge_secant {a b t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htb : t ≤ b)
    (hpos : 0 < Real.sqrt a + Real.sqrt b) :
    Real.sqrt a + (t - a) / (Real.sqrt a + Real.sqrt b) ≤ Real.sqrt t := by
  have hsa : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have hst : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have ht0 : 0 ≤ t := ha.trans hat
  have hb0 : 0 ≤ b := ht0.trans htb
  have hta : Real.sqrt a ≤ Real.sqrt t := Real.sqrt_le_sqrt hat
  have htb' : Real.sqrt t ≤ Real.sqrt b := Real.sqrt_le_sqrt htb
  have hta_sq : t - a = (Real.sqrt t - Real.sqrt a) * (Real.sqrt t + Real.sqrt a) := by
    have h1 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0
    have h2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
    nlinarith only [h1, h2]
  have hdiff : (Real.sqrt t - Real.sqrt a) * (Real.sqrt a + Real.sqrt b) - (t - a) =
      (Real.sqrt t - Real.sqrt a) * (Real.sqrt b - Real.sqrt t) := by
    rw [hta_sq]; ring
  have hnn : 0 ≤ (Real.sqrt t - Real.sqrt a) * (Real.sqrt b - Real.sqrt t) :=
    mul_nonneg (sub_nonneg.mpr hta) (sub_nonneg.mpr htb')
  have hdiv : (t - a) / (Real.sqrt a + Real.sqrt b) ≤ Real.sqrt t - Real.sqrt a := by
    rw [div_le_iff₀ hpos]
    linarith only [hdiff, hnn]
  linarith only [hdiv]

/-- Master 2D Heron-perimeter lemma: if any one side `w ∈ {Rc, Rd, Rcd}` of the triangle
`O (Yc, Zc) (Yd, Zd)` satisfies `|Yc Zd - Yd Zc| ≤ H' · w` with `0 ≤ H' ≤ 32 / 29`, then
`25 · (Yc Zd - Yd Zc)² ≤ (Rc + Rd + Rcd)³`. -/
private lemma diam100_master_heron {Yc Zc Yd Zd H' : ℝ}
    (hH0 : 0 ≤ H') (hHle : H' ≤ 32 / 29)
    (hside :
      |Yc * Zd - Yd * Zc| ≤ H' * Real.sqrt (Yc ^ 2 + Zc ^ 2) ∨
      |Yc * Zd - Yd * Zc| ≤ H' * Real.sqrt (Yd ^ 2 + Zd ^ 2) ∨
      |Yc * Zd - Yd * Zc| ≤ H' * Real.sqrt ((Yc - Yd) ^ 2 + (Zc - Zd) ^ 2)) :
    25 * (Yc * Zd - Yd * Zc) ^ 2 ≤
      (Real.sqrt (Yc ^ 2 + Zc ^ 2) + Real.sqrt (Yd ^ 2 + Zd ^ 2) +
        Real.sqrt ((Yc - Yd) ^ 2 + (Zc - Zd) ^ 2)) ^ 3 := by
  let a := Real.sqrt (Yc ^ 2 + Zc ^ 2)
  let b := Real.sqrt (Yd ^ 2 + Zd ^ 2)
  let c := Real.sqrt ((Yc - Yd) ^ 2 + (Zc - Zd) ^ 2)
  let S := a + b + c
  let D2 := |Yc * Zd - Yd * Zc|
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hS : 0 ≤ S := by dsimp [S]; linarith only [ha, hb, hc]
  have ha2 : a ^ 2 = Yc ^ 2 + Zc ^ 2 := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = Yd ^ 2 + Zd ^ 2 := Real.sq_sqrt (by positivity)
  have hc2 : c ^ 2 = (Yc - Yd) ^ 2 + (Zc - Zd) ^ 2 := Real.sq_sqrt (by positivity)
  -- Exact 2D Heron identity: `4 * D2^2 = S * (a+b-c) * (a+c-b) * (b+c-a)`.
  have hheron : 4 * D2 ^ 2 = S * (a + b - c) * (a + c - b) * (b + c - a) := by
    have hD2 : D2 ^ 2 = (Yc * Zd - Yd * Zc) ^ 2 := sq_abs _
    have h1 : 4 * (Yc * Zd - Yd * Zc) ^ 2 =
        4 * (Yc ^ 2 + Zc ^ 2) * (Yd ^ 2 + Zd ^ 2) -
        ((Yc ^ 2 + Zc ^ 2) + (Yd ^ 2 + Zd ^ 2) - ((Yc - Yd) ^ 2 + (Zc - Zd) ^ 2)) ^ 2 := by ring
    rw [hD2, h1, ← ha2, ← hb2, ← hc2]
    dsimp [S]; ring
  -- Triangle inequalities for `(a, b, c)`:
  have htri_c : c ≤ a + b := by
    apply (pow_le_pow_iff_left₀ hc (add_nonneg ha hb) (by decide : (2 : ℕ) ≠ 0)).1
    rw [hc2]
    have hcs : -(Yc * Yd + Zc * Zd) ≤ a * b := by
      have hsq : (Yc * Zd - Yd * Zc) ^ 2 =
          (Yc ^ 2 + Zc ^ 2) * (Yd ^ 2 + Zd ^ 2) - (Yc * Yd + Zc * Zd) ^ 2 := by ring
      rw [← ha2, ← hb2] at hsq
      nlinarith only [hsq, sq_nonneg (Yc * Zd - Yd * Zc), mul_nonneg ha hb]
    have hexp : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by ring
    rw [hexp, ha2, hb2]
    linarith only [hcs]
  have htri_b : b ≤ a + c := by
    apply (pow_le_pow_iff_left₀ hb (add_nonneg ha hc) (by decide : (2 : ℕ) ≠ 0)).1
    rw [hb2]
    have hcs : Yc * (Yd - Yc) + Zc * (Zd - Zc) ≤ a * c := by
      have hsq : (Yc * (Zd - Zc) - (Yd - Yc) * Zc) ^ 2 =
          (Yc ^ 2 + Zc ^ 2) * ((Yc - Yd) ^ 2 + (Zc - Zd) ^ 2) -
          (Yc * (Yd - Yc) + Zc * (Zd - Zc)) ^ 2 := by ring
      rw [← ha2, ← hc2] at hsq
      nlinarith only [hsq, sq_nonneg (Yc * (Zd - Zc) - (Yd - Yc) * Zc), mul_nonneg ha hc]
    have hexp : (a + c) ^ 2 = a ^ 2 + c ^ 2 + 2 * (a * c) := by ring
    rw [hexp, ha2, hc2]
    nlinarith only [hcs]
  have htri_a : a ≤ b + c := by
    apply (pow_le_pow_iff_left₀ ha (add_nonneg hb hc) (by decide : (2 : ℕ) ≠ 0)).1
    rw [ha2]
    have hcs : Yd * (Yc - Yd) + Zd * (Zc - Zd) ≤ b * c := by
      have hsq : (Yd * (Zc - Zd) - (Yc - Yd) * Zd) ^ 2 =
          (Yd ^ 2 + Zd ^ 2) * ((Yc - Yd) ^ 2 + (Zc - Zd) ^ 2) -
          (Yd * (Yc - Yd) + Zd * (Zc - Zd)) ^ 2 := by ring
      rw [← hb2, ← hc2] at hsq
      nlinarith only [hsq, sq_nonneg (Yd * (Zc - Zd) - (Yc - Yd) * Zd), mul_nonneg hb hc]
    have hexp : (b + c) ^ 2 = b ^ 2 + c ^ 2 + 2 * (b * c) := by ring
    rw [hexp, hb2, hc2]
    nlinarith only [hcs]
  -- Core step: for any side `w ≥ 0` with `2*w ≤ S`, `4 * D2^2 ≤ S * (S - 2*w) * w^2`,
  -- and `D2 ≤ H' * w`, conclude `12500 * D2^4 ≤ 16 * H'^2 * S^6`.
  have hcore (w : ℝ) (hw : 0 ≤ w) (hwS : 2 * w ≤ S)
      (hHw : 4 * D2 ^ 2 ≤ S * (S - 2 * w) * w ^ 2) (hDw : D2 ≤ H' * w) :
      25 * (Yc * Zd - Yd * Zc) ^ 2 ≤ S ^ 3 := by
    have hDw2 : D2 ^ 2 ≤ H' ^ 2 * w ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hDw 2
      simpa only [mul_pow] using this
    have hprod : 4 * D2 ^ 4 ≤ H' ^ 2 * S * ((S - 2 * w) * w ^ 4) := by
      calc
        4 * D2 ^ 4 = (4 * D2 ^ 2) * D2 ^ 2 := by ring
        _ ≤ (S * (S - 2 * w) * w ^ 2) * (H' ^ 2 * w ^ 2) :=
            mul_le_mul hHw hDw2 (sq_nonneg _) (by positivity)
        _ = H' ^ 2 * S * ((S - 2 * w) * w ^ 4) := by ring
    have hsos : 3125 * ((S - 2 * w) * w ^ 4) ≤ 16 * S ^ 5 := by
      have hid : 16 * S ^ 5 - 3125 * ((S - 2 * w) * w ^ 4) =
          (5 * w - 2 * S) ^ 2 *
            (250 * w ^ 3 + 75 * w ^ 2 * S + 20 * w * S ^ 2 + 4 * S ^ 3) := by ring
      have hnn : 0 ≤ (5 * w - 2 * S) ^ 2 *
            (250 * w ^ 3 + 75 * w ^ 2 * S + 20 * w * S ^ 2 + 4 * S ^ 3) := by positivity
      linarith only [hid, hnn]
    have h12500 : 12500 * D2 ^ 4 ≤ 16 * H' ^ 2 * S ^ 6 := by
      calc
        12500 * D2 ^ 4 = 3125 * (4 * D2 ^ 4) := by ring
        _ ≤ 3125 * (H' ^ 2 * S * ((S - 2 * w) * w ^ 4)) :=
            mul_le_mul_of_nonneg_left hprod (by norm_num)
        _ = H' ^ 2 * S * (3125 * ((S - 2 * w) * w ^ 4)) := by ring
        _ ≤ H' ^ 2 * S * (16 * S ^ 5) := mul_le_mul_of_nonneg_left hsos (by positivity)
        _ = 16 * H' ^ 2 * S ^ 6 := by ring
    have hHsq : 16 * H' ^ 2 ≤ 20 := by
      have : H' ^ 2 ≤ (32 / 29 : ℝ) ^ 2 := pow_le_pow_left₀ hH0 hHle 2
      nlinarith only [this]
    have h625 : 625 * D2 ^ 4 ≤ S ^ 6 := by
      have h1 : 16 * H' ^ 2 * S ^ 6 ≤ 20 * S ^ 6 :=
        mul_le_mul_of_nonneg_right hHsq (pow_nonneg hS 6)
      linarith only [h12500, h1]
    apply (pow_le_pow_iff_left₀ (by positivity : 0 ≤ 25 * (Yc * Zd - Yd * Zc) ^ 2)
      (pow_nonneg hS 3) (by decide : (2 : ℕ) ≠ 0)).1
    have hD4 : ((Yc * Zd - Yd * Zc) ^ 2) ^ 2 = D2 ^ 4 := by
      have : D2 ^ 2 = (Yc * Zd - Yd * Zc) ^ 2 := sq_abs _
      nlinarith only [this]
    calc
      (25 * (Yc * Zd - Yd * Zc) ^ 2) ^ 2 = 625 * D2 ^ 4 := by
        rw [mul_pow, hD4]; ring
      _ ≤ S ^ 6 := h625
      _ = (S ^ 3) ^ 2 := by ring
  rcases hside with hDa | hDb | hDc
  · refine hcore a ha (by dsimp [S]; linarith only [htri_a]) ?_ hDa
    have h1 : 4 * D2 ^ 2 = S * ((S - 2 * a) * (a ^ 2 - (b - c) ^ 2)) := by
      rw [hheron]; dsimp [S]; ring
    rw [h1]
    have hle : (S - 2 * a) * (a ^ 2 - (b - c) ^ 2) ≤ (S - 2 * a) * a ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (b - c)])
        (by dsimp [S]; linarith only [htri_a])
    nlinarith only [hle, hS]
  · refine hcore b hb (by dsimp [S]; linarith only [htri_b]) ?_ hDb
    have h1 : 4 * D2 ^ 2 = S * ((S - 2 * b) * (b ^ 2 - (a - c) ^ 2)) := by
      rw [hheron]; dsimp [S]; ring
    rw [h1]
    have hle : (S - 2 * b) * (b ^ 2 - (a - c) ^ 2) ≤ (S - 2 * b) * b ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (a - c)])
        (by dsimp [S]; linarith only [htri_b])
    nlinarith only [hle, hS]
  · refine hcore c hc (by dsimp [S]; linarith only [htri_c]) ?_ hDc
    have h1 : 4 * D2 ^ 2 = S * ((S - 2 * c) * (c ^ 2 - (a - b) ^ 2)) := by
      rw [hheron]; dsimp [S]; ring
    rw [h1]
    have hle : (S - 2 * c) * (c ^ 2 - (a - b) ^ 2) ≤ (S - 2 * c) * c ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (a - b)])
        (by dsimp [S]; linarith only [htri_c])
    nlinarith only [hle, hS]

/-- Pythagorean linear minorant: `k₁² + k₂² = 1 → k₁ x + k₂ y ≤ √(x² + y²)`. -/
private lemma pyth_linear_le_sqrt {k1 k2 x y : ℝ} (hk : k1 ^ 2 + k2 ^ 2 = 1) :
    k1 * x + k2 * y ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
  by_cases h : k1 * x + k2 * y ≤ 0
  · exact h.trans (Real.sqrt_nonneg _)
  · push Not at h
    apply (pow_le_pow_iff_left₀ h.le (Real.sqrt_nonneg _) (by decide : (2 : ℕ) ≠ 0)).1
    rw [Real.sq_sqrt (by positivity)]
    have hid : (k1 ^ 2 + k2 ^ 2) * (x ^ 2 + y ^ 2) - (k1 * x + k2 * y) ^ 2 =
        (k2 * x - k1 * y) ^ 2 := by ring
    rw [hk, one_mul] at hid
    linarith only [hid, sq_nonneg (k2 * x - k1 * y)]

/-- One-line AM-GM cubic bound: for `A, B, Y ≥ 0`, `27 · A² · B · Y² ≤ 4 · (A · Y + B)³`. -/
private lemma amgm_cubic_linear {A B Y : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hY : 0 ≤ Y) :
    27 * A ^ 2 * B * Y ^ 2 ≤ 4 * (A * Y + B) ^ 3 := by
  have hid : 4 * (A * Y + B) ^ 3 - 27 * A ^ 2 * B * Y ^ 2 =
      (A * Y - 2 * B) ^ 2 * (4 * A * Y + B) := by ring
  have hnn : 0 ≤ (A * Y - 2 * B) ^ 2 * (4 * A * Y + B) := by positivity
  linarith only [hid, hnn]

/-- Quadratic minorant `(9315 + 358 t - t²) / 3528 ≤ √t` valid for all `t ≥ 25`. -/
private lemma sqrt_ge_quad25 {t : ℝ} (ht : 25 ≤ t) :
    (9315 + 358 * t - t ^ 2) / 3528 ≤ Real.sqrt t := by
  let x := Real.sqrt t
  have hx5 : 5 ≤ x := by
    have h25 : (5 : ℝ) = Real.sqrt 25 := by norm_num
    rw [h25]; exact Real.sqrt_le_sqrt ht
  have hx2 : x ^ 2 = t := Real.sq_sqrt (by linarith only [ht])
  have hid : 3528 * x - (9315 + 358 * x ^ 2 - (x ^ 2) ^ 2) =
      (x - 5) * (x - 9) ^ 2 * (x + 23) := by ring
  have hnn : 0 ≤ (x - 5) * (x - 9) ^ 2 * (x + 23) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hx5) (sq_nonneg _)) (by linarith only [hx5])
  rw [hx2] at hid
  linarith only [hid, hnn]

/-- Quadratic minorant `(5880 + 267 t - t²) / 2366 ≤ √t` valid for all `t ≥ 36`. -/
private lemma sqrt_ge_quad36 {t : ℝ} (ht : 36 ≤ t) :
    (5880 + 267 * t - t ^ 2) / 2366 ≤ Real.sqrt t := by
  let x := Real.sqrt t
  have hx6 : 6 ≤ x := by
    have h36 : (6 : ℝ) = Real.sqrt 36 := by norm_num
    rw [h36]; exact Real.sqrt_le_sqrt ht
  have hx2 : x ^ 2 = t := Real.sq_sqrt (by linarith only [ht])
  have hid : 2366 * x - (5880 + 267 * x ^ 2 - (x ^ 2) ^ 2) =
      (x - 6) * (x - 7) ^ 2 * (x + 20) := by ring
  have hnn : 0 ≤ (x - 6) * (x - 7) ^ 2 * (x + 20) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hx6) (sq_nonneg _)) (by linarith only [hx6])
  rw [hx2] at hid
  linarith only [hid, hnn]

/-- Poly 0 (`Z_d = -q ≤ 0`, `1 ≤ p ≤ 2`, `0 ≤ q ≤ p`, `q ≥ u p`): exact Bernstein certificate. -/
private lemma diam100_poly0 {p q : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hq0 : 0 ≤ q) (hqp : q ≤ p) :
    12500 * q ^ 2 * (1 - 2 / 5 * p) ^ 2 ≤ 27 * (7 + 4 / 5 * q) ^ 2 * (7 * p - 4 * q) := by
  let u := p - 1
  let v := 2 - p
  let w := q
  let z := p - q
  have hu : 0 ≤ u := sub_nonneg.mpr hp1
  have hv : 0 ≤ v := sub_nonneg.mpr hp2
  have hw : 0 ≤ w := hq0
  have hz : 0 ≤ z := sub_nonneg.mpr hqp
  have hp_pos : 0 < p := by linarith only [hp1]
  have hid : 25 * p ^ 3 *
      (27 * (7 + 4 / 5 * q) ^ 2 * (7 * p - 4 * q) - 12500 * q ^ 2 * (1 - 2 / 5 * p) ^ 2) =
      v ^ 4 * (
        231525 * z ^ 3 + 615195 * w * z ^ 2 + 396099 * w ^ 2 * z + 10701 * w ^ 3)
      + u * v ^ 3 * (
        1157625 * z ^ 3 + 3128895 * w * z ^ 2 + 2099643 * w ^ 2 * z + 116277 * w ^ 3)
      + u ^ 2 * v ^ 2 * (
        2083725 * z ^ 3 + 5748435 * w * z ^ 2 + 4144507 * w ^ 2 * z + 448693 * w ^ 3)
      + u ^ 3 * v * (
        1620675 * z ^ 3 + 4570965 * w * z ^ 2 + 3627505 * w ^ 2 * z + 642655 * w ^ 3)
      + u ^ 4 * (
        463050 * z ^ 3 + 1336230 * w * z ^ 2 + 1136542 * w ^ 2 * z + 249538 * w ^ 3) := by
    dsimp [u, v, w, z]; ring
  have hnn : 0 ≤ 25 * p ^ 3 *
      (27 * (7 + 4 / 5 * q) ^ 2 * (7 * p - 4 * q) - 12500 * q ^ 2 * (1 - 2 / 5 * p) ^ 2) := by
    rw [hid]; positivity
  nlinarith only [hnn, pow_pos hp_pos 3]

/-- Poly 1 (`Z_d = -q ≤ 0`, `1 ≤ p ≤ 2`, `0 ≤ q ≤ p`, `u p ≥ q`): exact Bernstein certificate. -/
private lemma diam100_poly1 {p q : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hq0 : 0 ≤ q) (hqp : q ≤ p) :
    2 * (1 + q) * (50 * p - 2 * ((27 / 5 * (7 * p - 4 * q) + 36) / 13)) ^ 2 ≤
      p * (4 - p) * (7 * ((27 / 5 * (7 * p - 4 * q) + 36) / 13) + 50 * q) ^ 2 := by
  let u := p - 1
  let v := 2 - p
  let w := q
  let z := p - q
  have hu : 0 ≤ u := sub_nonneg.mpr hp1
  have hv : 0 ≤ v := sub_nonneg.mpr hp2
  have hw : 0 ≤ w := hq0
  have hz : 0 ≤ z := sub_nonneg.mpr hqp
  have hp_pos : 0 < p := by linarith only [hp1]
  have hid : 4225 * p ^ 3 *
      (p * (4 - p) * (7 * ((27 / 5 * (7 * p - 4 * q) + 36) / 13) + 50 * q) ^ 2 -
        2 * (1 + q) * (50 * p - 2 * ((27 / 5 * (7 * p - 4 * q) + 36) / 13)) ^ 2) =
      v ^ 4 * (
        7395379 * z ^ 3 + 46047493 * w * z ^ 2 + 86305277 * w ^ 2 * z + 47559851 * w ^ 3)
      + u * v ^ 3 * (
        34571292 * z ^ 3 + 237246772 * w * z ^ 2 + 479116900 * w ^ 2 * z + 275788236 * w ^ 3)
      + u ^ 2 * v ^ 2 * (
        55093168 * z ^ 3 + 420753648 * w * z ^ 2 + 932954640 * w ^ 2 * z + 565614544 * w ^ 3)
      + u ^ 3 * v * (
        32720016 * z ^ 3 + 281173424 * w * z ^ 2 + 715733104 * w ^ 2 * z + 465413456 * w ^ 3)
      + u ^ 4 * (
        3052432 * z ^ 3 + 39768944 * w * z ^ 2 + 150920816 * w ^ 2 * z + 113457808 * w ^ 3) := by
    dsimp [u, v, w, z]; ring
  have hnn : 0 ≤ 4225 * p ^ 3 *
      (p * (4 - p) * (7 * ((27 / 5 * (7 * p - 4 * q) + 36) / 13) + 50 * q) ^ 2 -
        2 * (1 + q) * (50 * p - 2 * ((27 / 5 * (7 * p - 4 * q) + 36) / 13)) ^ 2) := by
    rw [hid]; positivity
  nlinarith only [hnn, pow_pos hp_pos 3]

/-- Poly 2a (`[3/4, 2] × [0, 1/2]`): exact Bernstein certificate. -/
private lemma diam100_poly2a {p zd : ℝ}
    (hp1 : 3 / 4 ≤ p) (hp2 : p ≤ 2) (hz1 : 0 ≤ zd) (hz2 : zd ≤ 1 / 2) :
    let t2 := 27 * (108 / 85 * p + 209 / 205 * zd)
    let S2 := (9315 + 358 * t2 - t2 ^ 2) / 3528
    2 * (1 - zd) * (10 * p - 77 / 205 * S2) ^ 2 ≤
      p * (4 - p) * (126 / 85 * S2 - 10 * zd) ^ 2 := by
  intro t2 S2
  let u := p - 3 / 4
  let v := 2 - p
  let w := zd
  let z := 1 / 2 - zd
  have hu : 0 ≤ u := sub_nonneg.mpr hp1
  have hv : 0 ≤ v := sub_nonneg.mpr hp2
  have hw : 0 ≤ w := hz1
  have hz : 0 ≤ z := sub_nonneg.mpr hz2
  have hid : (1371616815147015703369140625 / 32 : ℝ) *
      (p * (4 - p) * (126 / 85 * S2 - 10 * zd) ^ 2 -
        2 * (1 - zd) * (10 * p - 77 / 205 * S2) ^ 2) =
      v ^ 6 * (
        26840975137371948552716535552 * z ^ 5 + 106628605439498267853730376448 * w * z ^ 4
        + 164070083996688281932747642080 * w ^ 2 * z ^ 3
        + 121465394097586720483827578400 * w ^ 3 * z ^ 2
        + 43028827433068918265465205375 * w ^ 4 * z + 5846033279437117575165091875 * w ^ 5)
      + u * v ^ 5 * (
        207643212317988766169359675392 * z ^ 5 + 831398023148247278182901724288 * w * z ^ 4
        + 1294027539083798697110999806400 * w ^ 2 * z ^ 3
        + 974591942864806154305579033800 * w ^ 3 * z ^ 2
        + 354478711341665116089359161500 * w ^ 4 * z + 50160374226756889851999867500 * w ^ 5)
      + u ^ 2 * v ^ 4 * (
        623496667168667911213215364480 * z ^ 5 + 2518615388992956251511019307520 * w * z ^ 4
        + 3973026757972831547272761818600 * w ^ 2 * z ^ 3
        + 3055234572345495905601346922800 * w ^ 3 * z ^ 2
        + 1148389413722583397759509200250 * w ^ 4 * z + 171065071266525056560025108750 * w ^ 5)
      + u ^ 3 * v ^ 3 * (
        918430389270369363959664087040 * z ^ 5 + 3739193500703317695228217760160 * w * z ^ 4
        + 5976357897739414636935884826000 * w ^ 2 * z ^ 3
        + 4697379122308422840743517680200 * w ^ 3 * z ^ 2
        + 1830356683678932565012696105500 * w ^ 4 * z + 288575272664835173172382852500 * w ^ 5)
      + u ^ 4 * v ^ 2 * (
        668412069176742774549132224880 * z ^ 5 + 2723007508557647644131173621520 * w * z ^ 4
        + 4377368655564128384849965644200 * w ^ 2 * z ^ 3
        + 3493787527412924215629530860800 * w ^ 3 * z ^ 2
        + 1405488008259087062355097314375 * w ^ 4 * z + 234475890770280719420395656875 * w ^ 5)
      + u ^ 5 * v * (
        203815266972419853192549382912 * z ^ 5 + 812576193551257607315613429888 * w * z ^ 4
        + 1284989495864995077459536305280 * w ^ 2 * z ^ 3
        + 1024283491192418364706480273600 * w ^ 3 * z ^ 2
        + 424849873158903320036289438000 * w ^ 4 * z + 76795828749000021637043405000 * w ^ 5)
      + u ^ 6 * (
        10803764643239833427528770432 * z ^ 5 + 33239252238942839335908358848 * w * z ^ 4
        + 37555510807005041661143332800 * w ^ 2 * z ^ 3
        + 22413138162085362251069125600 * w ^ 3 * z ^ 2
        + 11102056590984044863371735000 * w ^ 4 * z + 3809087889593675526860017500 * w ^ 5) := by
    dsimp [S2, t2, u, v, w, z]; ring
  have hnn : 0 ≤ (1371616815147015703369140625 / 32 : ℝ) *
      (p * (4 - p) * (126 / 85 * S2 - 10 * zd) ^ 2 -
        2 * (1 - zd) * (10 * p - 77 / 205 * S2) ^ 2) := by
    rw [hid]; positivity
  linarith only [hnn]

/-- Poly 2b (`[3/2, 2] × [1/2, 1]`): exact Bernstein certificate. -/
private lemma diam100_poly2b {p zd : ℝ}
    (hp1 : 3 / 2 ≤ p) (hp2 : p ≤ 2) (hz1 : 1 / 2 ≤ zd) (hz2 : zd ≤ 1) :
    let t2 := 27 * (108 / 85 * p + 209 / 205 * zd)
    let S2 := (9315 + 358 * t2 - t2 ^ 2) / 3528
    2 * (1 - zd) * (10 * p - 77 / 205 * S2) ^ 2 ≤
      p * (4 - p) * (126 / 85 * S2 - 10 * zd) ^ 2 := by
  intro t2 S2
  let u := p - 3 / 2
  let v := 2 - p
  let w := zd - 1 / 2
  let z := 1 - zd
  have hu : 0 ≤ u := sub_nonneg.mpr hp1
  have hv : 0 ≤ v := sub_nonneg.mpr hp2
  have hw : 0 ≤ w := sub_nonneg.mpr hz1
  have hz : 0 ≤ z := sub_nonneg.mpr hz2
  have hid : (87783476169409005015625 / 2 : ℝ) *
      (p * (4 - p) * (126 / 85 * S2 - 10 * zd) ^ 2 -
        2 * (1 - zd) * (10 * p - 77 / 205 * S2) ^ 2) =
      v ^ 6 * (
        3331599322667766329077969686 * z ^ 5 + 13036673662178202559903438815 * w * z ^ 4
        + 22262222693036578278090181200 * w ^ 2 * z ^ 3
        + 22134928560018220012144488000 * w ^ 3 * z ^ 2
        + 12972776993643761325605760000 * w ^ 4 * z + 3395033349499922651174400000 * w ^ 5)
      + u * v ^ 5 * (
        19952919516394071243523127174 * z ^ 5 + 80774654244641291513622694988 * w * z ^ 4
        + 144943457036089348944246296240 * w ^ 2 * z ^ 3
        + 151275926333570814887323688000 * w ^ 3 * z ^ 2
        + 91061307456109536305077184000 * w ^ 4 * z + 23907322804470285834590720000 * w ^ 5)
      + u ^ 2 * v ^ 4 * (
        48103616995531798486926315587 * z ^ 5 + 202374869198413708132319059370 * w * z ^ 4
        + 383693555364343982251772581488 * w ^ 2 * z ^ 3
        + 421892991160973434413171619040 * w ^ 3 * z ^ 2
        + 261702249422849821094120710400 * w ^ 4 * z + 69232109858562048644055168000 * w ^ 5)
      + u ^ 3 * v ^ 3 * (
        58887203146985489193460553400 * z ^ 5 + 259723300282651649242807382652 * w * z ^ 4
        + 525808191014691918881855724880 * w ^ 2 * z ^ 3
        + 613460903582400434924562709248 * w ^ 3 * z ^ 2
        + 393976318368610615485620125440 * w ^ 4 * z + 105488239912200725202534630400 * w ^ 5)
      + u ^ 4 * v ^ 2 * (
        37560052906462697229189871400 * z ^ 5 + 176938270388764033221256147775 * w * z ^ 4
        + 390398331824662093678522962272 * w ^ 2 * z ^ 3
        + 489384199563131078221776922400 * w ^ 3 * z ^ 2
        + 327543385210268494553246417408 * w ^ 4 * z + 89179848424721763374652419840 * w ^ 5)
      + u ^ 5 * v * (
        11107761975534310137878356250 * z ^ 5 + 58600781507567128998120057200 * w * z ^ 4
        + 147095946504283288966436448000 * w ^ 2 * z ^ 3
        + 202478971574029403633023185152 * w ^ 3 * z ^ 2
        + 142541524814295779978307560960 * w ^ 4 * z + 39665699586606282194169618432 * w ^ 5)
      + u ^ 6 * (
        952271972398418881715004375 * z ^ 5 + 6747205576238177601307110000 * w * z ^ 4
        + 21490050254490006104623986400 * w ^ 2 * z ^ 3
        + 33800247787346024318287795200 * w ^ 3 * z ^ 2
        + 25359021802987906556267603712 * w ^ 4 * z + 7253927228640368913460105216 * w ^ 5) := by
    dsimp [S2, t2, u, v, w, z]; ring
  have hnn : 0 ≤ (87783476169409005015625 / 2 : ℝ) *
      (p * (4 - p) * (126 / 85 * S2 - 10 * zd) ^ 2 -
        2 * (1 - zd) * (10 * p - 77 / 205 * S2) ^ 2) := by
    rw [hid]; positivity
  linarith only [hnn]

/-- Poly 2c (`[3/4, 3/2] × [1/2, 1]`): exact Bernstein certificate. -/
private lemma diam100_poly2c {p zd : ℝ}
    (hp1 : 3 / 4 ≤ p) (hp2 : p ≤ 3 / 2) (hz1 : 1 / 2 ≤ zd) (hz2 : zd ≤ 1) :
    let t2 := 27 * (108 / 85 * p + 209 / 205 * zd)
    let Sq := (5880 + 267 * t2 - t2 ^ 2) / 2366
    2 * (1 - zd) * (10 * p - 77 / 205 * Sq) ^ 2 ≤
      p * (4 - p) * (126 / 85 * Sq - 10 * zd) ^ 2 := by
  intro t2 Sq
  let u := p - 3 / 4
  let v := 3 / 2 - p
  let w := zd - 1 / 2
  let z := 1 - zd
  have hu : 0 ≤ u := sub_nonneg.mpr hp1
  have hv : 0 ≤ v := sub_nonneg.mpr hp2
  have hw : 0 ≤ w := sub_nonneg.mpr hz1
  have hz : 0 ≤ z := sub_nonneg.mpr hz2
  have hid : (37300755837459257994921890625 / 1024 : ℝ) *
      (p * (4 - p) * (126 / 85 * Sq - 10 * zd) ^ 2 -
        2 * (1 - zd) * (10 * p - 77 / 205 * Sq) ^ 2) =
      v ^ 6 * (
        247898419930459055929845421875 * z ^ 6 + 958204002733280756176191753750 * w * z ^ 5
        + 1342763746860260439637601613675 * w ^ 2 * z ^ 4
        + 779173557037714096564847707140 * w ^ 3 * z ^ 3
        + 144616154829407777332547713788 * w ^ 4 * z ^ 2
        + 19148978103895108324359284352 * w ^ 5 * z + 21248216254762688165403995904 * w ^ 6)
      + u * v ^ 5 * (
        1872530991056371535710809240000 * z ^ 6 + 7531945405053976095340963970400 * w * z ^ 5
        + 11459676299194098341480846780880 * w ^ 2 * z ^ 4
        + 8190077368503311541875571864648 * w ^ 3 * z ^ 3
        + 3044783442735835112929410056328 * w ^ 4 * z ^ 2
        + 933569975011454884347247796208 * w ^ 5 * z + 278602015582437531442717554048 * w ^ 6)
      + u ^ 2 * v ^ 4 * (
        5720488039744799514072273424050 * z ^ 6 + 23954956530004752836964639640320 * w * z ^ 5
        + 39361018694500305803864824348278 * w ^ 2 * z ^ 4
        + 32919375396487930872309245677008 * w ^ 3 * z ^ 3
        + 16338041133117569225071248208152 * w ^ 4 * z ^ 2
        + 5910354136230044899863800536032 * w ^ 5 * z
        + 1365138195360054066129339872880 * w ^ 6)
      + u ^ 3 * v ^ 3 * (
        8960898292691554736331966366660 * z ^ 6 + 38954035923932448806679227770848 * w * z ^ 5
        + 68446961853810958552400823059388 * w ^ 2 * z ^ 4
        + 64366838420238939774694369610952 * w ^ 3 * z ^ 3
        + 37551843866997639991156422446712 * w ^ 4 * z ^ 2
        + 14786466949025969854534422863760 * w ^ 5 * z
        + 3147637279697205156018808372800 * w ^ 6)
      + u ^ 4 * v ^ 2 * (
        7468881900587674269941592745563 * z ^ 6 + 33500804958183339211707543907878 * w * z ^ 5
        + 62203891072810251057717995939067 * w ^ 2 * z ^ 4
        + 63917886187385122191819866762892 * w ^ 3 * z ^ 3
        + 41510569327652328684140677949340 * w ^ 4 * z ^ 2
        + 17392488690012087536384877715200 * w ^ 5 * z
        + 3627837534530294928112021752000 * w ^ 6)
      + u ^ 5 * v * (
        3084505716432045078027529913796 * z ^ 6 + 14182607598430331799972724328688 * w * z ^ 5
        + 27596848010171852038644496411212 * w ^ 2 * z ^ 4
        + 30565273824786077949604200449520 * w ^ 3 * z ^ 3
        + 21675666576894157756114066045200 * w ^ 4 * z ^ 2
        + 9636971103763078466926794792000 * w ^ 5 * z
        + 2027832223481433343717627200000 * w ^ 6)
      + u ^ 6 * (
        479399146292726290003508822904 * z ^ 6 + 2247018474749510576406030131604 * w * z ^ 5
        + 4576800244641408329459467759500 * w ^ 2 * z ^ 4
        + 5480404600131317703018479656800 * w ^ 3 * z ^ 3
        + 4260054866663643871809148086000 * w ^ 4 * z ^ 2
        + 2027411261708602340496917280000 * w ^ 5 * z
        + 438580078991652128649302400000 * w ^ 6) := by
    dsimp [Sq, t2, u, v, w, z]; ring
  have hnn : 0 ≤ (37300755837459257994921890625 / 1024 : ℝ) *
      (p * (4 - p) * (126 / 85 * Sq - 10 * zd) ^ 2 -
        2 * (1 - zd) * (10 * p - 77 / 205 * Sq) ^ 2) := by
    rw [hid]; positivity
  linarith only [hnn]

/-- Helper for Subcase 3b (`3/4 < p ≤ 2`, `0 < Zd ≤ 1`): proves
`100 * (Zd + u * p)² ≤ 27 * A² * B` via the 3-rectangle Bernstein partition. -/
private lemma diam100_case3b_hi {p Zd u : ℝ}
    (hp34 : 3 / 4 < p) (hp2 : p ≤ 2) (hZd0 : 0 < Zd) (hZd_hi : Zd ≤ 1)
    (hu0 : 0 ≤ u) (hu_hi : p * (4 - p) * u ^ 2 ≤ 2 * (1 - Zd)) :
    100 * (Zd + u * p) ^ 2 ≤
      27 * (126 / 85 + 77 / 205 * u) ^ 2 * (108 / 85 * p + 209 / 205 * Zd) := by
  let A := 126 / 85 + 77 / 205 * u
  let B := 108 / 85 * p + 209 / 205 * Zd
  let t2 := 27 * B
  have ht2_lo : 25 ≤ t2 := by dsimp [t2, B]; linarith only [hp34, hZd0]
  have ht2_hi : t2 ≤ 100 := by dsimp [t2, B]; linarith only [hp2, hZd_hi]
  have hp4_pos : 0 < p * (4 - p) := by nlinarith only [hp34, hp2]
  have finish_with (S_min : ℝ) (hS0 : 0 ≤ S_min) (hSle : S_min ≤ Real.sqrt t2)
      (hpos1 : 0 ≤ 126 / 85 * S_min - 10 * Zd) (hpos2 : 0 ≤ 10 * p - 77 / 205 * S_min)
      (hpoly : 2 * (1 - Zd) * (10 * p - 77 / 205 * S_min) ^ 2 ≤
        p * (4 - p) * (126 / 85 * S_min - 10 * Zd) ^ 2) :
      100 * (Zd + u * p) ^ 2 ≤ 27 * A ^ 2 * B := by
    have hlin_sq : ((10 * p - 77 / 205 * S_min) * u) ^ 2 ≤
        (126 / 85 * S_min - 10 * Zd) ^ 2 := by
      have hmul : p * (4 - p) * ((10 * p - 77 / 205 * S_min) * u) ^ 2 ≤
          p * (4 - p) * (126 / 85 * S_min - 10 * Zd) ^ 2 := by
        calc
          p * (4 - p) * ((10 * p - 77 / 205 * S_min) * u) ^ 2
            = (p * (4 - p) * u ^ 2) * (10 * p - 77 / 205 * S_min) ^ 2 := by ring
          _ ≤ (2 * (1 - Zd)) * (10 * p - 77 / 205 * S_min) ^ 2 :=
              mul_le_mul_of_nonneg_right hu_hi (sq_nonneg _)
          _ ≤ p * (4 - p) * (126 / 85 * S_min - 10 * Zd) ^ 2 := hpoly
      exact le_of_mul_le_mul_left hmul hp4_pos
    have hlin : (10 * p - 77 / 205 * S_min) * u ≤ 126 / 85 * S_min - 10 * Zd := by
      nlinarith only [hlin_sq, hpos1, hpos2, hu0]
    have h10 : 10 * (Zd + u * p) ≤ S_min * A := by dsimp [A]; linarith only [hlin]
    have hSsq : S_min ^ 2 ≤ t2 := by
      have := pow_le_pow_left₀ hS0 hSle 2
      rwa [Real.sq_sqrt (by linarith only [ht2_lo])] at this
    have h10sq : (10 * (Zd + u * p)) ^ 2 ≤ (S_min * A) ^ 2 :=
      pow_le_pow_left₀ (by nlinarith only [hZd0, hu0, hp34]) h10 2
    calc
      100 * (Zd + u * p) ^ 2 = (10 * (Zd + u * p)) ^ 2 := by ring
      _ ≤ S_min ^ 2 * A ^ 2 := by simpa only [mul_pow] using h10sq
      _ ≤ t2 * A ^ 2 := mul_le_mul_of_nonneg_right hSsq (sq_nonneg A)
      _ = 27 * A ^ 2 * B := by dsimp [t2]; ring
  have hrt_le10 : Real.sqrt t2 ≤ 10 := by
    have h100 : (10 : ℝ) = Real.sqrt 100 := by norm_num
    rw [h100]; exact Real.sqrt_le_sqrt ht2_hi
  by_cases hzd_half : Zd ≤ 1 / 2
  · let S2 := (9315 + 358 * t2 - t2 ^ 2) / 3528
    have hS2_le : S2 ≤ Real.sqrt t2 := sqrt_ge_quad25 ht2_lo
    have hS2_ge5 : 5 ≤ S2 := by
      have hid : 3528 * (S2 - 5) = (t2 - 25) * (333 - t2) := by dsimp [S2]; ring
      have hnn : 0 ≤ (t2 - 25) * (333 - t2) :=
        mul_nonneg (sub_nonneg.mpr ht2_lo) (by linarith only [ht2_hi])
      linarith only [hid, hnn]
    exact finish_with S2 (by linarith only [hS2_ge5]) hS2_le
      (by linarith only [hS2_ge5, hzd_half])
      (by linarith only [hp34, hS2_le, hrt_le10])
      (diam100_poly2a hp34.le hp2 hZd0.le hzd_half)
  · push Not at hzd_half
    by_cases hp32 : 3 / 2 ≤ p
    · let S2 := (9315 + 358 * t2 - t2 ^ 2) / 3528
      have hS2_le : S2 ≤ Real.sqrt t2 := sqrt_ge_quad25 ht2_lo
      have ht2_64 : 64 ≤ t2 := by dsimp [t2, B]; linarith only [hp32, hzd_half]
      have hS2_ge7 : 7 ≤ S2 := by
        have hid : 3528 * (S2 - 7) = (t2 - 64) * (294 - t2) + 3435 := by dsimp [S2]; ring
        have hnn : 0 ≤ (t2 - 64) * (294 - t2) + 3435 := by nlinarith only [ht2_64, ht2_hi]
        linarith only [hid, hnn]
      exact finish_with S2 (by linarith only [hS2_ge7]) hS2_le
        (by linarith only [hS2_ge7, hZd_hi])
        (by linarith only [hp32, hS2_le, hrt_le10])
        (diam100_poly2b hp32 hp2 hzd_half.le hZd_hi)
    · push Not at hp32
      let Sq := (5880 + 267 * t2 - t2 ^ 2) / 2366
      have ht2_36 : 36 ≤ t2 := by dsimp [t2, B]; linarith only [hp34, hzd_half]
      have ht2_81 : t2 ≤ 81 := by dsimp [t2, B]; linarith only [hp32, hZd_hi]
      have hSq_le : Sq ≤ Real.sqrt t2 := sqrt_ge_quad36 ht2_36
      have hSq_ge_lin : (t2 + 60) / 16 ≤ Sq := by
        have hid : 37856 * (Sq - (t2 + 60) / 16) = (t2 - 36) * (1330 - 16 * t2) := by
          dsimp [Sq]; ring
        have hnn : 0 ≤ (t2 - 36) * (1330 - 16 * t2) :=
          mul_nonneg (sub_nonneg.mpr ht2_36) (by linarith only [ht2_81])
        linarith only [hid, hnn]
      have hpos1 : 0 ≤ 126 / 85 * Sq - 10 * Zd := by
        have ht2_zd : 25 + 27 * Zd ≤ t2 := by dsimp [t2, B]; linarith only [hp34, hZd0]
        linarith only [hSq_ge_lin, ht2_zd, hZd_hi]
      exact finish_with Sq (by linarith only [hSq_ge_lin, ht2_36]) hSq_le
        hpos1 (by linarith only [hp34, hSq_le, hrt_le10])
        (diam100_poly2c hp34.le hp32.le hzd_half.le hZd_hi)

/-- Core 2D lens theorem (assuming `Zc ≤ Zd` and `0 ≤ Yc`):
`25 · (Yc Zd - Yd Zc)² ≤ (Rc + Rd + Rcd)³`. -/
private lemma diam100_2d_wlog {Yc Zc Yd Zd ε : ℝ}
    (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hYc : 0 ≤ Yc) (hZord : Zc ≤ Zd)
    (hZc_lo : -2 ≤ Zc) (_hZd_lo : -2 ≤ Zd)
    (hZc_top : Zc + ε * (Yc ^ 2 + Zc ^ 2) ≤ 1)
    (hZd_top : Zd + ε * (Yd ^ 2 + Zd ^ 2) ≤ 1)
    (hZc_bot : -2 * Zc - Zc ^ 2 / 4 ≤ ε * (Yc ^ 2 + Zc ^ 2))
    (hZd_bot : -2 * Zd - Zd ^ 2 / 4 ≤ ε * (Yd ^ 2 + Zd ^ 2))
    (hcd_bd : ε * ((Yc - Yd) ^ 2 + (Zc - Zd) ^ 2) ≤ 4) :
    25 * (Yc * Zd - Yd * Zc) ^ 2 ≤
      (Real.sqrt (Yc ^ 2 + Zc ^ 2) + Real.sqrt (Yd ^ 2 + Zd ^ 2) +
        Real.sqrt ((Yc - Yd) ^ 2 + (Zc - Zd) ^ 2)) ^ 3 := by
  let Rc := Real.sqrt (Yc ^ 2 + Zc ^ 2)
  let Rd := Real.sqrt (Yd ^ 2 + Zd ^ 2)
  let Rcd := Real.sqrt ((Yc - Yd) ^ 2 + (Zc - Zd) ^ 2)
  have hRc : 0 ≤ Rc := Real.sqrt_nonneg _
  have hRd : 0 ≤ Rd := Real.sqrt_nonneg _
  have hRcd : 0 ≤ Rcd := Real.sqrt_nonneg _
  have hRc2 : Rc ^ 2 = Yc ^ 2 + Zc ^ 2 := Real.sq_sqrt (by positivity)
  have hRd2 : Rd ^ 2 = Yd ^ 2 + Zd ^ 2 := Real.sq_sqrt (by positivity)
  have hRcd2 : Rcd ^ 2 = (Yc - Yd) ^ 2 + (Zc - Zd) ^ 2 := Real.sq_sqrt (by positivity)
  have hZc_hi : Zc ≤ 1 := by nlinarith only [hZc_top, hε0, sq_nonneg Yc, sq_nonneg Zc]
  have hZd_hi : Zd ≤ 1 := by nlinarith only [hZd_top, hε0, sq_nonneg Yd, sq_nonneg Zd]
  have hYc_le_Rc : Yc ≤ Rc := by
    have : Yc ^ 2 ≤ Rc ^ 2 := by rw [hRc2]; linarith only [sq_nonneg Zc]
    nlinarith only [this, hYc, hRc]
  have habs_Yd_le_Rd : |Yd| ≤ Rd := by
    have : |Yd| ^ 2 ≤ Rd ^ 2 := by rw [sq_abs, hRd2]; linarith only [sq_nonneg Zd]
    nlinarith only [this, abs_nonneg Yd, hRd]
  have habs_diff_le_Rcd : |Yc - Yd| ≤ Rcd := by
    have : |Yc - Yd| ^ 2 ≤ Rcd ^ 2 := by rw [sq_abs, hRcd2]; linarith only [sq_nonneg (Zc - Zd)]
    nlinarith only [this, abs_nonneg (Yc - Yd), hRcd]
  -- Eliminate `ε`:
  have helim_cd : (-2 * Zc - Zc ^ 2 / 4) * Rcd ^ 2 ≤ 4 * Rc ^ 2 := by
    rw [hRc2, hRcd2]
    have hmul : ε * ((-2 * Zc - Zc ^ 2 / 4) * ((Yc - Yd) ^ 2 + (Zc - Zd) ^ 2)) ≤
        ε * (4 * (Yc ^ 2 + Zc ^ 2)) := by
      by_cases hneg : -2 * Zc - Zc ^ 2 / 4 ≤ 0
      · have h1 : (-2 * Zc - Zc ^ 2 / 4) * ((Yc - Yd) ^ 2 + (Zc - Zd) ^ 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)
        have h2 : 0 ≤ 4 * (Yc ^ 2 + Zc ^ 2) := by positivity
        nlinarith only [hε0, h1, h2]
      · push Not at hneg
        have := mul_le_mul hZc_bot hcd_bd (by positivity) (by positivity)
        nlinarith only [this]
    exact le_of_mul_le_mul_left hmul hε0
  have helim_dc : (-2 * Zd - Zd ^ 2 / 4) * Rcd ^ 2 ≤ 4 * Rd ^ 2 := by
    rw [hRd2, hRcd2]
    have hmul : ε * ((-2 * Zd - Zd ^ 2 / 4) * ((Yc - Yd) ^ 2 + (Zc - Zd) ^ 2)) ≤
        ε * (4 * (Yd ^ 2 + Zd ^ 2)) := by
      by_cases hneg : -2 * Zd - Zd ^ 2 / 4 ≤ 0
      · have h1 : (-2 * Zd - Zd ^ 2 / 4) * ((Yc - Yd) ^ 2 + (Zc - Zd) ^ 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)
        have h2 : 0 ≤ 4 * (Yd ^ 2 + Zd ^ 2) := by positivity
        nlinarith only [hε0, h1, h2]
      · push Not at hneg
        have := mul_le_mul hZd_bot hcd_bd (by positivity) (by positivity)
        nlinarith only [this]
    exact le_of_mul_le_mul_left hmul hε0
  have helim_c_d : (-2 * Zc - Zc ^ 2 / 4) * Rd ^ 2 ≤ (1 - Zd) * Rc ^ 2 := by
    rw [hRc2, hRd2]
    have hmul : ε * ((-2 * Zc - Zc ^ 2 / 4) * (Yd ^ 2 + Zd ^ 2)) ≤
        ε * ((1 - Zd) * (Yc ^ 2 + Zc ^ 2)) := by
      by_cases hneg : -2 * Zc - Zc ^ 2 / 4 ≤ 0
      · have h1 : (-2 * Zc - Zc ^ 2 / 4) * (Yd ^ 2 + Zd ^ 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)
        have h2 : 0 ≤ (1 - Zd) * (Yc ^ 2 + Zc ^ 2) :=
          mul_nonneg (by linarith only [hZd_hi]) (by positivity)
        nlinarith only [hε0, h1, h2]
      · push Not at hneg
        have h1 : ε * (Yd ^ 2 + Zd ^ 2) ≤ 1 - Zd := by linarith only [hZd_top]
        have := mul_le_mul hZc_bot h1 (by positivity) (by positivity)
        nlinarith only [this]
    exact le_of_mul_le_mul_left hmul hε0
  have helim_d_c : (-2 * Zd - Zd ^ 2 / 4) * Rc ^ 2 ≤ (1 - Zc) * Rd ^ 2 := by
    rw [hRc2, hRd2]
    have hmul : ε * ((-2 * Zd - Zd ^ 2 / 4) * (Yc ^ 2 + Zc ^ 2)) ≤
        ε * ((1 - Zc) * (Yd ^ 2 + Zd ^ 2)) := by
      by_cases hneg : -2 * Zd - Zd ^ 2 / 4 ≤ 0
      · have h1 : (-2 * Zd - Zd ^ 2 / 4) * (Yc ^ 2 + Zc ^ 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg (by positivity)
        have h2 : 0 ≤ (1 - Zc) * (Yd ^ 2 + Zd ^ 2) :=
          mul_nonneg (by linarith only [hZc_hi]) (by positivity)
        nlinarith only [hε0, h1, h2]
      · push Not at hneg
        have h1 : ε * (Yc ^ 2 + Zc ^ 2) ≤ 1 - Zc := by linarith only [hZc_top]
        have := mul_le_mul hZd_bot h1 (by positivity) (by positivity)
        nlinarith only [this]
    exact le_of_mul_le_mul_left hmul hε0
  have hRc_bot4 : 4 * (-2 * Zc - Zc ^ 2 / 4) ≤ Rc ^ 2 := by
    rw [hRc2]; nlinarith only [hZc_bot, hε4, sq_nonneg Yc, sq_nonneg Zc]
  have hRd_bot4 : 4 * (-2 * Zd - Zd ^ 2 / 4) ≤ Rd ^ 2 := by
    rw [hRd2]; nlinarith only [hZd_bot, hε4, sq_nonneg Yd, sq_nonneg Zd]
  -- Case 1: `0 ≤ Zc` (so `0 ≤ Zc ≤ Zd ≤ 1`).
  by_cases hZc0 : 0 ≤ Zc
  · apply diam100_master_heron (H' := 1) (by norm_num) (by norm_num)
    have hZd0 : 0 ≤ Zd := hZc0.trans hZord
    by_cases hYd0 : Yd ≤ 0
    · right; right
      have h1 : |Yc * Zd - Yd * Zc| = Yc * Zd + (-Yd) * Zc := by
        rw [abs_of_nonneg (by nlinarith only [hYc, hZd0, hYd0, hZc0])]; ring
      have h2 : Yc - Yd = |Yc - Yd| := (abs_of_nonneg (by linarith only [hYc, hYd0])).symm
      rw [one_mul, h1]
      calc
        Yc * Zd + (-Yd) * Zc ≤ Yc * 1 + (-Yd) * 1 := by
          nlinarith only [hYc, hYd0, hZc_hi, hZd_hi]
        _ = |Yc - Yd| := by linarith only [h2]
        _ ≤ Rcd := habs_diff_le_Rcd
    · push Not at hYd0
      by_cases hcmp : Yd * Zc ≤ Yc * Zd
      · left
        rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hcmp)]
        nlinarith only [hYc, hYd0, hZc0, hZd_hi, hYc_le_Rc]
      · right; left
        rw [one_mul, abs_of_neg (sub_neg.mpr (lt_of_not_ge hcmp))]
        have hYd_le : Yd ≤ Rd := by simpa [abs_of_pos hYd0] using habs_Yd_le_Rd
        nlinarith only [hYc, hYd0, hZd0, hZc_hi, hYd_le]
  -- Now `Zc < 0`. Set `p := -Zc ∈ (0, 2]`.
  push Not at hZc0
  let p := -Zc
  have hp0 : 0 < p := neg_pos.mpr hZc0
  have hp2 : p ≤ 2 := by dsimp [p]; linarith only [hZc_lo]
  have hZc_eq : Zc = -p := by dsimp [p]; ring
  have hYc2_ge : 8 * p - 2 * p ^ 2 ≤ Yc ^ 2 := by
    have : 4 * (2 * p - p ^ 2 / 4) ≤ Yc ^ 2 + p ^ 2 := by
      have h1 := hRc_bot4; rw [hRc2, hZc_eq] at h1; linarith only [h1]
    linarith only [this]
  have hRc2_le : Rc ^ 2 ≤ 3 / 2 * Yc ^ 2 := by
    rw [hRc2, hZc_eq]
    have hp_sq : p ^ 2 ≤ 1 / 2 * (8 * p - 2 * p ^ 2) := by nlinarith only [hp0, hp2]
    linarith only [hp_sq, hYc2_ge]
  -- Exact `(8 - p)` cancellation: `p * (4 - p) * Yd ^ 2 ≤ 2 * (1 - Zd) * Yc ^ 2`.
  have hcancel_c : p * (4 - p) * Yd ^ 2 ≤ 2 * (1 - Zd) * Yc ^ 2 := by
    have h1 : (8 - 2 * p) * (Yc ^ 2 + p ^ 2) ≤ (8 - p) * Yc ^ 2 := by
      have hid : (8 - p) * Yc ^ 2 - (8 - 2 * p) * (Yc ^ 2 + p ^ 2) =
          p * (Yc ^ 2 - (8 * p - 2 * p ^ 2)) := by ring
      nlinarith only [hid, hp0, hYc2_ge]
    have h2 : p * (8 - p) / 4 * Yd ^ 2 ≤ (1 - Zd) * (Yc ^ 2 + p ^ 2) := by
      have h3 := helim_c_d
      rw [hRc2, hRd2, hZc_eq] at h3
      have h4 : (2 * p - p ^ 2 / 4) * (Yd ^ 2 + Zd ^ 2) - p * (8 - p) / 4 * Yd ^ 2 =
          p * (8 - p) / 4 * Zd ^ 2 := by ring
      have h5 : 0 ≤ p * (8 - p) / 4 * Zd ^ 2 :=
        mul_nonneg (by nlinarith only [hp0, hp2]) (sq_nonneg Zd)
      linarith only [h3, h4, h5]
    have h8p : 0 < 8 - p := by linarith only [hp2]
    have hmul : (8 - p) * (p * (4 - p) * Yd ^ 2) ≤ (8 - p) * (2 * (1 - Zd) * Yc ^ 2) := by
      have hmul1 := mul_le_mul_of_nonneg_left h2 (by linarith only [hp2] : 0 ≤ 8 - 2 * p)
      have hmul2 := mul_le_mul_of_nonneg_left h1 (by linarith only [hZd_hi] : 0 ≤ 1 - Zd)
      nlinarith only [hmul1, hmul2]
    exact le_of_mul_le_mul_left hmul h8p
  -- Case 2: `Yd ≤ 0` (opposite `Y` signs!).
  by_cases hYd_neg : Yd ≤ 0
  · apply diam100_master_heron (H' := 1) (by norm_num) (by norm_num)
    let yd := -Yd
    have hyd : 0 ≤ yd := neg_nonneg.mpr hYd_neg
    have hsum_le : Yc + yd ≤ Rcd := by
      have h1 : Yc + yd = |Yc - Yd| := by
        dsimp [yd]; rw [abs_of_nonneg (by linarith only [hYc, hYd_neg])]; ring
      linarith only [h1, habs_diff_le_Rcd]
    by_cases hZd0 : 0 ≤ Zd
    · -- Subcase 2a: `0 ≤ Zd`, `|Yc Zd - Yd Zc| = |Yc Zd - yd p|`.
      have heq_det : Yc * Zd - Yd * Zc = Yc * Zd - yd * p := by dsimp [yd, p]; ring
      rw [heq_det]
      by_cases hcmp : yd * p ≤ Yc * Zd
      · left; rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hcmp)]
        nlinarith only [hYc, hyd, hp0, hZd_hi, hYc_le_Rc]
      · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hcmp))]
        by_cases hp1 : p ≤ 1
        · right; left; rw [one_mul]
          have hyd_le : yd ≤ Rd := by
            have : yd = |Yd| := by dsimp [yd]; exact (abs_of_nonpos hYd_neg).symm
            linarith only [this, habs_Yd_le_Rd]
          nlinarith only [hYc, hZd0, hyd, hp1, hyd_le]
        · push Not at hp1
          right; right; rw [one_mul]
          -- Show `(p - 1) * yd ≤ Yc`, hence `yd * p ≤ Yc + yd ≤ Rcd`.
          have h32 : 3 / 2 * p * yd ^ 2 ≤ Rc ^ 2 := by
            have h1 := helim_c_d
            rw [hZc_eq] at h1
            have h2 : 3 / 2 * p ≤ 2 * p - p ^ 2 / 4 := by nlinarith only [hp0, hp2]
            have h3 : yd ^ 2 ≤ Rd ^ 2 := by
              rw [hRd2]; dsimp [yd]; linarith only [sq_nonneg Zd]
            have h4 : (1 - Zd) * Rc ^ 2 ≤ Rc ^ 2 := by nlinarith only [hZd0, sq_nonneg Rc]
            have h5 : 3 / 2 * p * yd ^ 2 ≤ (2 * p - p ^ 2 / 4) * Rd ^ 2 :=
              mul_le_mul h2 h3 (sq_nonneg yd) (by nlinarith only [hp0, hp2])
            linarith only [h1, h4, h5]
          have hpy : p * yd ^ 2 ≤ Yc ^ 2 := by linarith only [h32, hRc2_le]
          have hpm1 : (p - 1) ^ 2 ≤ p := by nlinarith only [hp1, hp2]
          have hsq_le : ((p - 1) * yd) ^ 2 ≤ Yc ^ 2 := by
            calc
              ((p - 1) * yd) ^ 2 = (p - 1) ^ 2 * yd ^ 2 := by ring
              _ ≤ p * yd ^ 2 := mul_le_mul_of_nonneg_right hpm1 (sq_nonneg yd)
              _ ≤ Yc ^ 2 := hpy
          have hlin : (p - 1) * yd ≤ Yc := by nlinarith only [hsq_le, hYc, hyd, hp1]
          nlinarith only [hlin, hsum_le, hYc, hZd0]
    · -- Subcase 2b: `Zd < 0`, set `q := -Zd ∈ (0, p]`.
      push Not at hZd0
      let q := -Zd
      have hq0 : 0 < q := neg_pos.mpr hZd0
      have hqp : q ≤ p := by dsimp [p, q]; linarith only [hZord]
      have hq2 : q ≤ 2 := hqp.trans hp2
      have hZd_eq : Zd = -q := by dsimp [q]; ring
      have heq_det : |Yc * Zd - Yd * Zc| = Yc * q + yd * p := by
        have : Yc * Zd - Yd * Zc = -(Yc * q + yd * p) := by dsimp [yd, p, q]; ring
        rw [this, abs_neg, abs_of_nonneg (by positivity)]
      right; right; rw [one_mul, heq_det]
      by_cases hp1 : p ≤ 1
      · calc
          Yc * q + yd * p ≤ Yc * 1 + yd * 1 := by
            nlinarith only [hYc, hyd, hqp, hp1]
          _ ≤ Rcd := by linarith only [hsum_le]
      · push Not at hp1
        -- `4 * Yc^2 ≥ p * Rcd^2` and `4 * yd^2 ≥ q * Rcd^2`.
        have h4Yc : p * Rcd ^ 2 ≤ 4 * Yc ^ 2 := by
          have h1 := helim_cd; rw [hZc_eq] at h1
          have h2 : 3 / 2 * p ≤ 2 * p - p ^ 2 / 4 := by nlinarith only [hp0, hp2]
          have h3 : 3 / 2 * p * Rcd ^ 2 ≤ 4 * Rc ^ 2 := by
            have := mul_le_mul_of_nonneg_right h2 (sq_nonneg Rcd)
            linarith only [h1, this]
          linarith only [h3, hRc2_le]
        have hYd2_ge : 8 * q - 2 * q ^ 2 ≤ yd ^ 2 := by
          have h1 := hRd_bot4; rw [hRd2, hZd_eq] at h1
          have : yd ^ 2 = Yd ^ 2 := by dsimp [yd]; ring
          linarith only [h1, this]
        have hRd2_le : Rd ^ 2 ≤ 3 / 2 * yd ^ 2 := by
          rw [hRd2, hZd_eq]
          have h1 : yd ^ 2 = Yd ^ 2 := by dsimp [yd]; ring
          have hq_sq : q ^ 2 ≤ 1 / 2 * (8 * q - 2 * q ^ 2) := by nlinarith only [hq0, hq2]
          linarith only [hq_sq, hYd2_ge, h1]
        have h4yd : q * Rcd ^ 2 ≤ 4 * yd ^ 2 := by
          have h1 := helim_dc; rw [hZd_eq] at h1
          have h2 : 3 / 2 * q ≤ 2 * q - q ^ 2 / 4 := by nlinarith only [hq0, hq2]
          have h3 : 3 / 2 * q * Rcd ^ 2 ≤ 4 * Rd ^ 2 := by
            have := mul_le_mul_of_nonneg_right h2 (sq_nonneg Rcd)
            linarith only [h1, this]
          linarith only [h3, hRd2_le]
        let tp := Real.sqrt p
        let tq := Real.sqrt q
        have htp : 0 ≤ tp := Real.sqrt_nonneg p
        have htq : 0 ≤ tq := Real.sqrt_nonneg q
        have htp2 : tp ^ 2 = p := Real.sq_sqrt hp0.le
        have htq2 : tq ^ 2 = q := Real.sq_sqrt hq0.le
        have hYc_lo : tp * Rcd ≤ 2 * Yc := by
          have hsq : (tp * Rcd) ^ 2 ≤ (2 * Yc) ^ 2 := by
            rw [mul_pow, mul_pow, htp2]; linarith only [h4Yc]
          nlinarith only [hsq, htp, hRcd, hYc]
        have hyd_lo : tq * Rcd ≤ 2 * yd := by
          have hsq : (tq * Rcd) ^ 2 ≤ (2 * yd) ^ 2 := by
            rw [mul_pow, mul_pow, htq2]; linarith only [h4yd]
          nlinarith only [hsq, htq, hRcd, hyd]
        have hsum_t : (tp + tq) * Rcd ≤ 2 * Rcd := by linarith only [hYc_lo, hyd_lo, hsum_le]
        rcases hRcd.eq_or_lt with hRcd0 | hRcd_pos
        · have hYc0 : Yc = 0 := by linarith only [hsum_le, hRcd0, hYc, hyd]
          have hyd0 : yd = 0 := by linarith only [hsum_le, hRcd0, hYc, hyd]
          rw [hYc0, hyd0]; simp only [zero_mul, add_zero]; exact Real.sqrt_nonneg _
        · have ht_le2 : tp + tq ≤ 2 := by nlinarith only [hsum_t, hRcd_pos]
          have hq_le : q ≤ (2 - tp) ^ 2 := by
            have h1 : tq ≤ 2 - tp := by linarith only [ht_le2]
            have h2 := pow_le_pow_left₀ htq h1 2
            rwa [htq2] at h2
          have hstep1 : Yc * q + yd * p ≤ p * Rcd - tp / 2 * Rcd * (p - q) := by
            have hid : Yc * q + yd * p = p * (Yc + yd) - Yc * (p - q) := by ring
            have h1 : p * (Yc + yd) ≤ p * Rcd := mul_le_mul_of_nonneg_left hsum_le hp0.le
            have h2 : tp / 2 * Rcd * (p - q) ≤ Yc * (p - q) :=
              mul_le_mul_of_nonneg_right (by linarith only [hYc_lo]) (sub_nonneg.mpr hqp)
            linarith only [hid, h1, h2]
          have hstep2 : p * Rcd - tp / 2 * Rcd * (p - q) ≤ Rcd * (2 * tp - tp ^ 2) := by
            have h1 : p - (2 - tp) ^ 2 ≤ p - q := by linarith only [hq_le]
            have h2 : tp / 2 * Rcd * (p - (2 - tp) ^ 2) ≤ tp / 2 * Rcd * (p - q) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
            have hid : p * Rcd - tp / 2 * Rcd * (p - (2 - tp) ^ 2) = Rcd * (2 * tp - tp ^ 2) := by
              rw [← htp2]; ring
            linarith only [h2, hid]
          have hstep3 : Rcd * (2 * tp - tp ^ 2) ≤ Rcd := by
            nlinarith only [hRcd, sq_nonneg (tp - 1)]
          linarith only [hstep1, hstep2, hstep3]
  -- Case 3: `0 < Yd` (BOTH `0 ≤ Yc`, `0 < Yd`!)
  push Not at hYd_neg
  have hYd : 0 ≤ Yd := hYd_neg.le
  have hYc_pos : 0 < Yc := by
    have : 0 < 8 * p - 2 * p ^ 2 := by nlinarith only [hp0, hp2]
    nlinarith only [this, hYc2_ge, hYc]
  let u := Yd / Yc
  have hu0 : 0 ≤ u := div_nonneg hYd hYc_pos.le
  have hYd_eq : Yd = u * Yc := by dsimp [u]; field_simp [hYc_pos.ne']
  have hu_hi : p * (4 - p) * u ^ 2 ≤ 2 * (1 - Zd) := by
    have h1 : Yc ^ 2 * (p * (4 - p) * u ^ 2) ≤ Yc ^ 2 * (2 * (1 - Zd)) := by
      have heq : Yc ^ 2 * (p * (4 - p) * u ^ 2) = p * (4 - p) * Yd ^ 2 := by
        rw [hYd_eq]; ring
      rw [heq]; linarith only [hcancel_c]
    exact le_of_mul_le_mul_left h1 (sq_pos_of_pos hYc_pos)
  by_cases hZd0 : Zd ≤ 0
  · -- Subcase 3a: `Zd ≤ 0`. Set `q := -Zd ∈ [0, p]`.
    let q := -Zd
    have hq0 : 0 ≤ q := neg_nonneg.mpr hZd0
    have hqp : q ≤ p := by dsimp [p, q]; linarith only [hZord]
    have hq2 : q ≤ 2 := hqp.trans hp2
    have hZd_eq : Zd = -q := by dsimp [q]; ring
    by_cases hp1 : p ≤ 1
    · -- If `p ≤ 1`, then `0 ≤ q ≤ p ≤ 1`, so `|Yd p - Yc q| ≤ max(Rc, Rd)`.
      apply diam100_master_heron (H' := 1) (by norm_num) (by norm_num)
      have heq : Yc * Zd - Yd * Zc = Yd * p - Yc * q := by dsimp [p, q]; ring
      rw [heq]
      by_cases hcmp : Yc * q ≤ Yd * p
      · right; left; rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hcmp)]
        have hYd_le : Yd ≤ Rd := by simpa [abs_of_nonneg hYd] using habs_Yd_le_Rd
        nlinarith only [hYc, hq0, hYd, hp1, hYd_le]
      · left; rw [one_mul, abs_of_neg (sub_neg.mpr (lt_of_not_ge hcmp))]
        nlinarith only [hYc, hq0, hqp, hp1, hYd, hp0, hYc_le_Rc]
    · -- Now `1 < p ≤ 2`, `0 ≤ q ≤ p`. Use linear `5 * S ≥ (7 + 2 u) Yc + (7 p - 4 q)`.
      push Not at hp1
      have hRc_lin : 4 / 5 * Yc + 3 / 5 * p ≤ Rc := by
        have := pyth_linear_le_sqrt (k1 := 4 / 5) (k2 := 3 / 5) (x := Yc) (y := p) (by norm_num)
        dsimp [Rc]; rw [hZc_eq, neg_sq]; exact this
      have hRd_lin : Yd ≤ Rd := by simpa [abs_of_nonneg hYd] using habs_Yd_le_Rd
      have hRcd_lin : 3 / 5 * (Yc - Yd) + 4 / 5 * (p - q) ≤ Rcd := by
        have h1 := pyth_linear_le_sqrt (k1 := 3 / 5) (k2 := 4 / 5) (x := Yc - Yd) (y := p - q)
          (by norm_num)
        have hsq : (Yc - Yd) ^ 2 + (p - q) ^ 2 = (Yc - Yd) ^ 2 + (Zc - Zd) ^ 2 := by
          rw [hZc_eq, hZd_eq]; ring
        dsimp [Rcd]; rw [← hsq]; exact h1
      let A := (7 + 2 * u) / 5
      let B := (7 * p - 4 * q) / 5
      have hA0 : 0 ≤ A := by dsimp [A]; positivity
      have hB0 : 0 ≤ B := by dsimp [B]; linarith only [hp1, hqp]
      have hS_lin : A * Yc + B ≤ Rc + Rd + Rcd := by
        have : A * Yc + B =
            (4 / 5 * Yc + 3 / 5 * p) + Yd + (3 / 5 * (Yc - Yd) + 4 / 5 * (p - q)) := by
          dsimp [A, B]; rw [hYd_eq]; ring
        linarith only [this, hRc_lin, hRd_lin, hRcd_lin]
      have hamgm : 27 * A ^ 2 * B * Yc ^ 2 ≤ 4 * (Rc + Rd + Rcd) ^ 3 := by
        have h1 := amgm_cubic_linear hA0 hB0 hYc_pos.le
        have h2 : (A * Yc + B) ^ 3 ≤ (Rc + Rd + Rcd) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hS_lin 3
        linarith only [h1, h2]
      have hdet_eq : (Yc * Zd - Yd * Zc) ^ 2 = (u * p - q) ^ 2 * Yc ^ 2 := by
        rw [hZc_eq, hZd_eq, hYd_eq]; ring
      -- Suffices to show `100 * (u * p - q)^2 ≤ 27 * A^2 * B`!
      suffices hmain : 100 * (u * p - q) ^ 2 ≤ 27 * A ^ 2 * B by
        rw [hdet_eq]
        have h1 : 100 * (u * p - q) ^ 2 * Yc ^ 2 ≤ 27 * A ^ 2 * B * Yc ^ 2 :=
          mul_le_mul_of_nonneg_right hmain (sq_nonneg Yc)
        linarith only [h1, hamgm]
      by_cases hup : q ≤ u * p
      · -- Branch `u * p ≥ q`: use 1-line secant `L1 ≤ √(27 * B)` and `diam100_poly1`!
        let L1 := (27 / 5 * (7 * p - 4 * q) + 36) / 13
        have htB_lo : 16 ≤ 27 * B := by dsimp [B]; linarith only [hp1, hqp]
        have htB_hi : 27 * B ≤ 81 := by dsimp [B]; linarith only [hp2, hq0]
        have hL1_pos : 0 ≤ L1 := by dsimp [L1]; linarith only [hp1, hqp]
        have hL1_sq : L1 ^ 2 ≤ 27 * B := by
          have hid : 27 * B - L1 ^ 2 = (81 - 27 * B) * (27 * B - 16) / 169 := by
            dsimp [L1, B]; ring
          have hnn : 0 ≤ (81 - 27 * B) * (27 * B - 16) / 169 :=
            div_nonneg (mul_nonneg (sub_nonneg.mpr htB_hi) (sub_nonneg.mpr htB_lo)) (by norm_num)
          linarith only [hid, hnn]
        have hL1_le9 : L1 ≤ 9 := by nlinarith only [hL1_sq, htB_hi, hL1_pos]
        have hcoef_pos : 0 ≤ 50 * p - 2 * L1 := by linarith only [hp1, hL1_le9]
        have hpoly1 := diam100_poly1 hp1.le hp2 hq0 hqp
        have hu_hi' : p * (4 - p) * u ^ 2 ≤ 2 * (1 + q) := by
          have := hu_hi; rw [hZd_eq] at this; linarith only [this]
        have hp4_pos : 0 < p * (4 - p) := by nlinarith only [hp1, hp2]
        have hlin_sq : ((50 * p - 2 * L1) * u) ^ 2 ≤ (7 * L1 + 50 * q) ^ 2 := by
          have hmul : p * (4 - p) * ((50 * p - 2 * L1) * u) ^ 2 ≤
              p * (4 - p) * (7 * L1 + 50 * q) ^ 2 := by
            calc
              p * (4 - p) * ((50 * p - 2 * L1) * u) ^ 2
                = (p * (4 - p) * u ^ 2) * (50 * p - 2 * L1) ^ 2 := by ring
              _ ≤ (2 * (1 + q)) * (50 * p - 2 * L1) ^ 2 :=
                  mul_le_mul_of_nonneg_right hu_hi' (sq_nonneg _)
              _ ≤ p * (4 - p) * (7 * L1 + 50 * q) ^ 2 := by dsimp [L1]; exact hpoly1
          exact le_of_mul_le_mul_left hmul hp4_pos
        have hlin : (50 * p - 2 * L1) * u ≤ 7 * L1 + 50 * q := by
          nlinarith only [hlin_sq, hcoef_pos, hu0, hL1_pos, hq0]
        have h10 : 10 * (u * p - q) ≤ L1 * A := by
          dsimp [A]; linarith only [hlin]
        have h10sq : (10 * (u * p - q)) ^ 2 ≤ (L1 * A) ^ 2 :=
          pow_le_pow_left₀ (by linarith only [hup]) h10 2
        calc
          100 * (u * p - q) ^ 2 = (10 * (u * p - q)) ^ 2 := by ring
          _ ≤ L1 ^ 2 * A ^ 2 := by simpa only [mul_pow] using h10sq
          _ ≤ (27 * B) * A ^ 2 := mul_le_mul_of_nonneg_right hL1_sq (sq_nonneg A)
          _ = 27 * A ^ 2 * B := by ring
      · -- Branch `q > u * p`: derive `u ≥ 2 / 5 * q` and apply `diam100_poly0`.
        push Not at hup
        have hYd2_ge : 8 * q - 2 * q ^ 2 ≤ Yd ^ 2 := by
          have h1 := hRd_bot4; rw [hRd2, hZd_eq] at h1; linarith only [h1]
        have hcancel_d : q * (4 - q) * Yc ^ 2 ≤ 2 * (1 + p) * Yd ^ 2 := by
          have h1 : (8 - 2 * q) * (Yd ^ 2 + q ^ 2) ≤ (8 - q) * Yd ^ 2 := by
            have hid : (8 - q) * Yd ^ 2 - (8 - 2 * q) * (Yd ^ 2 + q ^ 2) =
                q * (Yd ^ 2 - (8 * q - 2 * q ^ 2)) := by ring
            nlinarith only [hid, hq0, hYd2_ge]
          have h2 : q * (8 - q) / 4 * Yc ^ 2 ≤ (1 + p) * (Yd ^ 2 + q ^ 2) := by
            have h3 := helim_d_c; rw [hRc2, hRd2, hZc_eq, hZd_eq] at h3
            have h4 : (2 * q - q ^ 2 / 4) * (Yc ^ 2 + p ^ 2) - q * (8 - q) / 4 * Yc ^ 2 =
                q * (8 - q) / 4 * p ^ 2 := by ring
            have h5 : 0 ≤ q * (8 - q) / 4 * p ^ 2 :=
              mul_nonneg (by nlinarith only [hq0, hq2]) (sq_nonneg p)
            linarith only [h3, h4, h5]
          have h8q : 0 < 8 - q := by linarith only [hq2]
          have hmul : (8 - q) * (q * (4 - q) * Yc ^ 2) ≤ (8 - q) * (2 * (1 + p) * Yd ^ 2) := by
            have hmul1 := mul_le_mul_of_nonneg_left h2 (by linarith only [hq2] : 0 ≤ 8 - 2 * q)
            have hmul2 := mul_le_mul_of_nonneg_left h1 (by linarith only [hp1] : 0 ≤ 1 + p)
            nlinarith only [hmul1, hmul2]
          exact le_of_mul_le_mul_left hmul h8q
        have hu_lo_sq : q * (4 - q) ≤ 2 * (1 + p) * u ^ 2 := by
          have h1 : Yc ^ 2 * (q * (4 - q)) ≤ Yc ^ 2 * (2 * (1 + p) * u ^ 2) := by
            have heq : Yc ^ 2 * (2 * (1 + p) * u ^ 2) = 2 * (1 + p) * Yd ^ 2 := by
              rw [hYd_eq]; ring
            rw [heq]; linarith only [hcancel_d]
          exact le_of_mul_le_mul_left h1 (sq_pos_of_pos hYc_pos)
        have hu_ge : 2 / 5 * q ≤ u := by
          have h1 : q ^ 2 ≤ q * (4 - q) := by nlinarith only [hq0, hq2]
          have h2 : 2 * (1 + p) * u ^ 2 ≤ 6 * u ^ 2 := by nlinarith only [hp2, sq_nonneg u]
          have h3 : (2 / 5 * q) ^ 2 ≤ u ^ 2 := by nlinarith only [h1, h2, hu_lo_sq]
          nlinarith only [h3, hq0, hu0]
        have hA_lo : (7 + 4 / 5 * q) / 5 ≤ A := by dsimp [A]; linarith only [hu_ge]
        have hC_hi : 0 ≤ q - u * p ∧ q - u * p ≤ q * (1 - 2 / 5 * p) := by
          refine ⟨by linarith only [hup], ?_⟩
          have : 2 / 5 * q * p ≤ u * p := mul_le_mul_of_nonneg_right hu_ge hp0.le
          linarith only [this]
        have hC_sq : (u * p - q) ^ 2 ≤ (q * (1 - 2 / 5 * p)) ^ 2 := by
          have : (q - u * p) ^ 2 ≤ (q * (1 - 2 / 5 * p)) ^ 2 :=
            pow_le_pow_left₀ hC_hi.1 hC_hi.2 2
          linarith only [this]
        have hA_sq : ((7 + 4 / 5 * q) / 5) ^ 2 ≤ A ^ 2 :=
          pow_le_pow_left₀ (by positivity) hA_lo 2
        have hpoly0 := diam100_poly0 hp1.le hp2 hq0 hqp
        calc
          100 * (u * p - q) ^ 2 ≤ 100 * (q * (1 - 2 / 5 * p)) ^ 2 :=
            mul_le_mul_of_nonneg_left hC_sq (by norm_num)
          _ = 12500 * q ^ 2 * (1 - 2 / 5 * p) ^ 2 / 125 := by ring
          _ ≤ 27 * (7 + 4 / 5 * q) ^ 2 * (7 * p - 4 * q) / 125 :=
              div_le_div_of_nonneg_right hpoly0 (by norm_num)
          _ = 27 * ((7 + 4 / 5 * q) / 5) ^ 2 * B := by dsimp [B]; ring
          _ ≤ 27 * A ^ 2 * B := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hA_sq (by norm_num)) hB0
  · -- Subcase 3b: `0 < Zd ≤ 1` (and `0 < Yc`, `0 < Yd`, `0 < p ≤ 2`).
    push Not at hZd0
    by_cases hp34 : p ≤ 3 / 4
    · -- If `p ≤ 3/4`, prove `|Yc Zd + Yd p| ≤ (32/29) * Rc` and finish by `diam100_master_heron`!
      apply diam100_master_heron (H' := 32 / 29) (by norm_num) (le_refl _)
      left
      have heq : |Yc * Zd - Yd * Zc| = Yc * Zd + Yd * p := by
        have : Yc * Zd - Yd * Zc = Yc * Zd + Yd * p := by rw [hZc_eq]; ring
        rw [this, abs_of_nonneg (by positivity)]
      rw [heq]
      have hYd_le : Yd ≤ Rd := by simpa [abs_of_nonneg hYd] using habs_Yd_le_Rd
      have h2912 : 29 / 12 * p ^ 2 ≤ 2 * p - p ^ 2 / 4 := by nlinarith only [hp0, hp34]
      have hpr : 29 / 12 * (p * Rd) ^ 2 ≤ (1 - Zd) * Rc ^ 2 := by
        have h1 := helim_c_d; rw [hZc_eq] at h1
        have h2 : 29 / 12 * p ^ 2 * Rd ^ 2 ≤ (2 * p - p ^ 2 / 4) * Rd ^ 2 :=
          mul_le_mul_of_nonneg_right h2912 (sq_nonneg Rd)
        linarith only [h1, h2]
      have hsq : (p * Rd) ^ 2 ≤ ((32 / 29 - Zd) * Rc) ^ 2 := by
        have hid : (32 / 29 - Zd) ^ 2 - 12 / 29 * (1 - Zd) = (Zd - 26 / 29) ^ 2 := by ring
        have h1 : 12 / 29 * (1 - Zd) ≤ (32 / 29 - Zd) ^ 2 := by
          linarith only [hid, sq_nonneg (Zd - 26 / 29)]
        have h2 : 12 / 29 * (1 - Zd) * Rc ^ 2 ≤ (32 / 29 - Zd) ^ 2 * Rc ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg Rc)
        nlinarith only [hpr, h2]
      have hlin : p * Rd ≤ (32 / 29 - Zd) * Rc := by
        have hnn1 : 0 ≤ p * Rd := mul_nonneg hp0.le hRd
        have hnn2 : 0 ≤ (32 / 29 - Zd) * Rc := mul_nonneg (by linarith only [hZd_hi]) hRc
        nlinarith only [hsq, hnn1, hnn2]
      nlinarith only [hlin, hYc_le_Rc, hYd_le, hZd0, hp0]
    · -- Now `3 / 4 < p ≤ 2`, `0 < Zd ≤ 1`. Use Pythagorean linear `S_lo` + `diam100_case3b_hi`!
      push Not at hp34
      have hRc_lin : 15 / 17 * Yc + 8 / 17 * p ≤ Rc := by
        have := pyth_linear_le_sqrt (k1 := 15 / 17) (k2 := 8 / 17) (x := Yc) (y := p) (by norm_num)
        dsimp [Rc]; rw [hZc_eq, neg_sq]; exact this
      have hRd_lin : 40 / 41 * Yd + 9 / 41 * Zd ≤ Rd := by
        have := pyth_linear_le_sqrt (k1 := 40 / 41) (k2 := 9 / 41) (x := Yd) (y := Zd) (by norm_num)
        dsimp [Rd]; exact this
      have hRcd_lin : 3 / 5 * (Yc - Yd) + 4 / 5 * (p + Zd) ≤ Rcd := by
        have h1 := pyth_linear_le_sqrt (k1 := 3 / 5) (k2 := 4 / 5) (x := Yc - Yd) (y := p + Zd)
          (by norm_num)
        have hsq : (Yc - Yd) ^ 2 + (p + Zd) ^ 2 = (Yc - Yd) ^ 2 + (Zc - Zd) ^ 2 := by
          rw [hZc_eq]; ring
        dsimp [Rcd]; rw [← hsq]; exact h1
      let A := 126 / 85 + 77 / 205 * u
      let B := 108 / 85 * p + 209 / 205 * Zd
      have hA0 : 0 ≤ A := by dsimp [A]; positivity
      have hB0 : 0 ≤ B := by dsimp [B]; positivity
      have hS_lin : A * Yc + B ≤ Rc + Rd + Rcd := by
        have : A * Yc + B =
            (15 / 17 * Yc + 8 / 17 * p) + (40 / 41 * Yd + 9 / 41 * Zd) +
            (3 / 5 * (Yc - Yd) + 4 / 5 * (p + Zd)) := by
          dsimp [A, B]; rw [hYd_eq]; ring
        linarith only [this, hRc_lin, hRd_lin, hRcd_lin]
      have hamgm : 27 * A ^ 2 * B * Yc ^ 2 ≤ 4 * (Rc + Rd + Rcd) ^ 3 := by
        have h1 := amgm_cubic_linear hA0 hB0 hYc_pos.le
        have h2 : (A * Yc + B) ^ 3 ≤ (Rc + Rd + Rcd) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hS_lin 3
        linarith only [h1, h2]
      have hdet_eq : (Yc * Zd - Yd * Zc) ^ 2 = (Zd + u * p) ^ 2 * Yc ^ 2 := by
        rw [hZc_eq, hYd_eq]; ring
      have hmain : 100 * (Zd + u * p) ^ 2 ≤ 27 * A ^ 2 * B :=
        diam100_case3b_hi hp34 hp2 hZd0 hZd_hi hu0 hu_hi
      rw [hdet_eq]
      have h1 : 100 * (Zd + u * p) ^ 2 * Yc ^ 2 ≤ 27 * A ^ 2 * B * Yc ^ 2 :=
        mul_le_mul_of_nonneg_right hmain (sq_nonneg Yc)
      linarith only [h1, hamgm]

/-- Symmetric 2D lens theorem (removing the WLOG assumptions `Zc ≤ Zd` and `0 ≤ Yc`). -/
private lemma diam100_2d {Yc Zc Yd Zd ε : ℝ}
    (hε0 : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hZc_lo : -2 ≤ Zc) (hZd_lo : -2 ≤ Zd)
    (hZc_top : Zc + ε * (Yc ^ 2 + Zc ^ 2) ≤ 1)
    (hZd_top : Zd + ε * (Yd ^ 2 + Zd ^ 2) ≤ 1)
    (hZc_bot : -2 * Zc - Zc ^ 2 / 4 ≤ ε * (Yc ^ 2 + Zc ^ 2))
    (hZd_bot : -2 * Zd - Zd ^ 2 / 4 ≤ ε * (Yd ^ 2 + Zd ^ 2))
    (hcd_bd : ε * ((Yc - Yd) ^ 2 + (Zc - Zd) ^ 2) ≤ 4) :
    25 * (Yc * Zd - Yd * Zc) ^ 2 ≤
      (Real.sqrt (Yc ^ 2 + Zc ^ 2) + Real.sqrt (Yd ^ 2 + Zd ^ 2) +
        Real.sqrt ((Yc - Yd) ^ 2 + (Zc - Zd) ^ 2)) ^ 3 := by
  have hsym_Y : ∀ {yc zc yd zd : ℝ},
      zc ≤ zd → -2 ≤ zc → -2 ≤ zd →
      zc + ε * (yc ^ 2 + zc ^ 2) ≤ 1 → zd + ε * (yd ^ 2 + zd ^ 2) ≤ 1 →
      -2 * zc - zc ^ 2 / 4 ≤ ε * (yc ^ 2 + zc ^ 2) →
      -2 * zd - zd ^ 2 / 4 ≤ ε * (yd ^ 2 + zd ^ 2) →
      ε * ((yc - yd) ^ 2 + (zc - zd) ^ 2) ≤ 4 →
      25 * (yc * zd - yd * zc) ^ 2 ≤
        (Real.sqrt (yc ^ 2 + zc ^ 2) + Real.sqrt (yd ^ 2 + zd ^ 2) +
          Real.sqrt ((yc - yd) ^ 2 + (zc - zd) ^ 2)) ^ 3 := by
    intro yc zc yd zd hord h1 h2 h3 h4 h5 h6 h7
    by_cases hyc : 0 ≤ yc
    · exact diam100_2d_wlog hε0 hε4 hyc hord h1 h2 h3 h4 h5 h6 h7
    · push Not at hyc
      have hres := diam100_2d_wlog (Yc := -yc) (Zc := zc) (Yd := -yd) (Zd := zd) hε0 hε4
        (by linarith only [hyc]) hord h1 h2
        (by simpa only [neg_sq] using h3)
        (by simpa only [neg_sq] using h4)
        (by simpa only [neg_sq] using h5)
        (by simpa only [neg_sq] using h6)
        (by
          have : (-yc - -yd) ^ 2 = (yc - yd) ^ 2 := by ring
          rwa [this])
      have hdet : (-yc * zd - -yd * zc) ^ 2 = (yc * zd - yd * zc) ^ 2 := by ring
      have hdiff : (-yc - -yd) ^ 2 = (yc - yd) ^ 2 := by ring
      simpa only [hdet, neg_sq, hdiff] using hres
  by_cases hord : Zc ≤ Zd
  · exact hsym_Y hord hZc_lo hZd_lo hZc_top hZd_top hZc_bot hZd_bot hcd_bd
  · push Not at hord
    have hres := hsym_Y (yc := Yd) (zc := Zd) (yd := Yc) (zd := Zc) hord.le hZd_lo hZc_lo
      hZd_top hZc_top hZd_bot hZc_bot
      (by
        have : (Yd - Yc) ^ 2 + (Zd - Zc) ^ 2 = (Yc - Yd) ^ 2 + (Zc - Zd) ^ 2 := by ring
        rwa [this])
    have hdet : (Yd * Zc - Yc * Zd) ^ 2 = (Yc * Zd - Yd * Zc) ^ 2 := by ring
    have hdiff : (Yd - Yc) ^ 2 + (Zd - Zc) ^ 2 = (Yc - Yd) ^ 2 + (Zc - Zd) ^ 2 := by ring
    rw [hdet, hdiff] at hres
    linarith only [hres]

/-- Sharp Chart-N diameter cut (`K = 100`): for four unit-sphere vertices with longest
squared edge `L = sqDist a b ∈ (0, 2]` (covering all of Chart N where `xᵢ · xⱼ ≥ 0`),
`100 · √(4 - L) · tetScore a b c d ≤ √L`. -/
theorem tetScore_le_sharp_diameter_100 {a b c d : Vec3}
    (ha : a.normSq = 1) (hb : b.normSq = 1) (hc : c.normSq = 1) (hd : d.normSq = 1)
    (hL : 0 < sqDist a b) (hL2 : sqDist a b ≤ 2)
    (hca : sqDist a c ≤ sqDist a b) (hcb : sqDist b c ≤ sqDist a b)
    (hda : sqDist a d ≤ sqDist a b) (hdb : sqDist b d ≤ sqDist a b)
    (hcd : sqDist c d ≤ sqDist a b) :
    100 * Real.sqrt (4 - sqDist a b) * tetScore a b c d ≤ Real.sqrt (sqDist a b) := by
  let L := sqDist a b
  let sL := Real.sqrt L
  let M := Real.sqrt (4 - L)
  have hL0 : 0 < L := hL
  have h4L : 2 ≤ 4 - L := by linarith only [hL2]
  have hsL : 0 < sL := Real.sqrt_pos.2 hL0
  have hM : 0 < M := Real.sqrt_pos.2 (by linarith only [h4L])
  have hsL2 : sL ^ 2 = L := Real.sq_sqrt hL0.le
  have hM2 : M ^ 2 = 4 - L := Real.sq_sqrt (by linarith only [h4L])
  let H := L / (4 * M)
  let ε := L / (4 * M ^ 2)
  have hH : 0 < H := by positivity
  have hε0 : 0 < ε := by positivity
  have hε4 : ε ≤ 1 / 4 := by
    dsimp [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hL2, h4L, hM2]
  -- Orthogonal frame `(ba, n, w)` with `ba = b - a`, `n = a + b`, `w = n × ba`.
  let ba : Vec3 := b - a
  let n : Vec3 := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩
  let w : Vec3 := n.cross ba
  have hba2 : ba.normSq = L := rfl
  have hn2 : n.normSq = 4 - L := by
    simp only [n, L, sqDist, Vec3.normSq, sub_x, sub_y, sub_z] at ha hb ⊢
    nlinarith only [ha, hb]
  have hnp : n.dot ba = 0 := by
    simp only [n, ba, Vec3.dot, Vec3.normSq, sub_x, sub_y, sub_z] at ha hb ⊢
    nlinarith only [ha, hb]
  -- Rescaled 2D coordinates `(Yc, Zc)` and `(Yd, Zd)`:
  let Yc := 4 * w.dot (c - a) / (L * sL)
  let Zc := 4 * n.dot (c - a) / L
  let Yd := 4 * w.dot (d - a) / (L * sL)
  let Zd := 4 * n.dot (d - a) / L
  -- Exact orthogonal projection identity: `M² · ‖ba × v‖² = (w · v)² + L · (n · v)²`.
  have hproj (v : Vec3) : M ^ 2 * (ba.cross v).normSq = w.dot v ^ 2 + L * n.dot v ^ 2 := by
    have hid : n.normSq * (ba.cross v).normSq - (w.dot v ^ 2 + ba.normSq * n.dot v ^ 2) =
        n.dot ba * (n.dot ba * v.normSq - 2 * ba.dot v * n.dot v) := by
      simp only [w, Vec3.cross, Vec3.dot, Vec3.normSq]; ring
    rw [hnp, zero_mul, hn2, ← hM2, hba2] at hid
    linarith only [hid]
  -- Rescaled radius identities: `Rc = F_{abc} / (sL * H)`, `Rd = F_{abd} / (sL * H)`.
  have hsq_rad (v : Vec3) :
      (4 * w.dot v / (L * sL)) ^ 2 + (4 * n.dot v / L) ^ 2 =
        (ba.cross v).normSq / (sL * H) ^ 2 := by
    have hp := hproj v
    have h1 : (ba.cross v).normSq / (sL * H) ^ 2 =
        16 * (M ^ 2 * (ba.cross v).normSq) / L ^ 3 := by
      dsimp [H]; field_simp [hL0.ne', hsL.ne', hM.ne']; rw [hsL2]; ring
    rw [h1, hp]
    field_simp [hL0.ne', hsL.ne']
    rw [hsL2]; ring
  have hRc_eq : Real.sqrt (Yc ^ 2 + Zc ^ 2) = faceDoubleArea a b c / (sL * H) := by
    have hfc : faceDoubleArea a b c ^ 2 = (ba.cross (c - a)).normSq := by
      dsimp [ba]; exact Real.sq_sqrt (normSq_nonneg _)
    have hsq : Real.sqrt (Yc ^ 2 + Zc ^ 2) ^ 2 = (faceDoubleArea a b c / (sL * H)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), hsq_rad (c - a), ← hfc, div_pow]
    have h1 : 0 ≤ Real.sqrt (Yc ^ 2 + Zc ^ 2) := Real.sqrt_nonneg _
    have h2 : 0 ≤ faceDoubleArea a b c / (sL * H) :=
      div_nonneg (faceDoubleArea_nonneg _ _ _) (by positivity)
    nlinarith only [hsq, h1, h2]
  have hRd_eq : Real.sqrt (Yd ^ 2 + Zd ^ 2) = faceDoubleArea a b d / (sL * H) := by
    have hfd : faceDoubleArea a b d ^ 2 = (ba.cross (d - a)).normSq := by
      dsimp [ba]; exact Real.sq_sqrt (normSq_nonneg _)
    have hsq : Real.sqrt (Yd ^ 2 + Zd ^ 2) ^ 2 = (faceDoubleArea a b d / (sL * H)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), hsq_rad (d - a), ← hfd, div_pow]
    have h1 : 0 ≤ Real.sqrt (Yd ^ 2 + Zd ^ 2) := Real.sqrt_nonneg _
    have h2 : 0 ≤ faceDoubleArea a b d / (sL * H) :=
      div_nonneg (faceDoubleArea_nonneg _ _ _) (by positivity)
    nlinarith only [hsq, h1, h2]
  have hRcd_le :
      Real.sqrt ((Yc - Yd) ^ 2 + (Zc - Zd) ^ 2) ≤
        (faceDoubleArea a c d + faceDoubleArea b c d) / (sL * H) := by
    have hdiff_w : w.dot (c - a) - w.dot (d - a) = w.dot (c - d) := by
      simp only [Vec3.dot, sub_x, sub_y, sub_z]; ring
    have hdiff_n : n.dot (c - a) - n.dot (d - a) = n.dot (c - d) := by
      simp only [Vec3.dot, sub_x, sub_y, sub_z]; ring
    have hcd_sq : (Yc - Yd) ^ 2 + (Zc - Zd) ^ 2 = (ba.cross (c - d)).normSq / (sL * H) ^ 2 := by
      have hY : Yc - Yd = 4 * w.dot (c - d) / (L * sL) := by
        dsimp [Yc, Yd]; rw [← sub_div, ← mul_sub, hdiff_w]
      have hZ : Zc - Zd = 4 * n.dot (c - d) / L := by
        dsimp [Zc, Zd]; rw [← sub_div, ← mul_sub, hdiff_n]
      rw [hY, hZ]
      exact hsq_rad (c - d)
    have hsurf : (ba.cross (c - d)).normSq ≤ (faceDoubleArea a c d + faceDoubleArea b c d) ^ 2 := by
      let n3 : Vec3 := (c - a).cross (d - a)
      let n4 : Vec3 := (d - b).cross (c - b)
      have hsum : (ba.cross (c - d)).normSq =
          (⟨n3.x + n4.x, n3.y + n4.y, n3.z + n4.z⟩ : Vec3).normSq := by
        simp only [ba, n3, n4, Vec3.cross, Vec3.normSq, sub_x, sub_y, sub_z]; ring
      have hn34 : (⟨n3.x + n4.x, n3.y + n4.y, n3.z + n4.z⟩ : Vec3).normSq =
          n3.normSq + n4.normSq + 2 * n3.dot n4 := by
        simp only [Vec3.normSq, Vec3.dot]; ring
      have hp32 : faceDoubleArea a c d ^ 2 = n3.normSq := Real.sq_sqrt (normSq_nonneg _)
      have hp42 : faceDoubleArea b c d ^ 2 = n4.normSq := by
        have hswap : n4.normSq = ((c - b).cross (d - b)).normSq := by
          simp only [n4, Vec3.cross, Vec3.normSq]; ring
        rw [hswap]; exact Real.sq_sqrt (normSq_nonneg _)
      have hcs : n3.dot n4 ≤ faceDoubleArea a c d * faceDoubleArea b c d := by
        have hcr := normSq_nonneg (n3.cross n4)
        rw [cross_normSq, ← hp32, ← hp42] at hcr
        nlinarith only [hcr, mul_nonneg (faceDoubleArea_nonneg a c d) (faceDoubleArea_nonneg b c d)]
      rw [hsum, hn34, ← hp32, ← hp42]
      nlinarith only [hcs]
    rw [Real.sqrt_le_iff]
    refine ⟨div_nonneg (add_nonneg (faceDoubleArea_nonneg _ _ _) (faceDoubleArea_nonneg _ _ _))
      (by positivity), ?_⟩
    rw [hcd_sq, div_pow]
    exact div_le_div_of_nonneg_right hsurf (by positivity)
  have hS_le :
      Real.sqrt (Yc ^ 2 + Zc ^ 2) + Real.sqrt (Yd ^ 2 + Zd ^ 2) +
        Real.sqrt ((Yc - Yd) ^ 2 + (Zc - Zd) ^ 2) ≤
        tetDoubleArea a b c d / (sL * H) := by
    rw [hRc_eq, hRd_eq]
    have h1 : faceDoubleArea a b c / (sL * H) + faceDoubleArea a b d / (sL * H) +
        (faceDoubleArea a c d + faceDoubleArea b c d) / (sL * H) =
        tetDoubleArea a b c d / (sL * H) := by
      dsimp [tetDoubleArea]; ring
    linarith only [hRcd_le, h1]
  -- Exact determinant identity: `M² · D = w·(c-a) · n·(d-a) - w·(d-a) · n·(c-a)`.
  have hD_eq : tetDet a b c d = sL * H ^ 2 * (Yc * Zd - Yd * Zc) := by
    have hdet_id :
        (n.normSq * ba.normSq - n.dot ba ^ 2) * det3 ba (c - a) (d - a) +
        (ba.normSq * (n.dot (c - a) * w.dot (d - a) - n.dot (d - a) * w.dot (c - a)) -
          n.dot ba * (ba.dot (c - a) * w.dot (d - a) - ba.dot (d - a) * w.dot (c - a))) = 0 := by
      simp only [w, Vec3.normSq, Vec3.dot, Vec3.cross, det3]; ring
    rw [hnp, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, zero_mul, sub_zero, hn2, ← hM2,
      hba2] at hdet_id
    have hM2D : M ^ 2 * tetDet a b c d =
        w.dot (c - a) * n.dot (d - a) - w.dot (d - a) * n.dot (c - a) := by
      change M ^ 2 * det3 ba (c - a) (d - a) = _
      have hLfac : L * (M ^ 2 * det3 ba (c - a) (d - a) -
          (w.dot (c - a) * n.dot (d - a) - w.dot (d - a) * n.dot (c - a))) = 0 := by
        linarith only [hdet_id]
      have h0 : M ^ 2 * det3 ba (c - a) (d - a) -
          (w.dot (c - a) * n.dot (d - a) - w.dot (d - a) * n.dot (c - a)) = 0 :=
        (mul_eq_zero.mp hLfac).resolve_left hL0.ne'
      linarith only [h0]
    dsimp [H, Yc, Zc, Yd, Zd]
    field_simp [hL0.ne', hsL.ne', hM.ne']
    linear_combination hM2D
  -- Exact 2D lens constraints for any unit vector `x` with `sqDist a x ≤ L`, `sqDist b x ≤ L`:
  have hlens (x : Vec3) (hx : x.normSq = 1) (hxa : sqDist a x ≤ L) (hxb : sqDist b x ≤ L) :
      let Yx := 4 * w.dot (x - a) / (L * sL)
      let Zx := 4 * n.dot (x - a) / L
      (-2 : ℝ) ≤ Zx ∧ Zx + ε * (Yx ^ 2 + Zx ^ 2) ≤ 1 ∧
        -2 * Zx - Zx ^ 2 / 4 ≤ ε * (Yx ^ 2 + Zx ^ 2) := by
    intro Yx Zx
    have hndot : n.dot (x - a) = (L - sqDist a x - sqDist b x) / 2 := by
      simp only [n, L, sqDist, Vec3.dot, Vec3.normSq, sub_x, sub_y, sub_z] at ha hx ⊢
      nlinarith only [ha, hx]
    have hZx_eq : Zx = 2 - 2 * (sqDist a x + sqDist b x) / L := by
      dsimp [Zx]; rw [hndot]; field_simp [hL0.ne']; ring
    have hZx_lo : -2 ≤ Zx := by
      rw [hZx_eq, mul_div_assoc]
      have : (sqDist a x + sqDist b x) / L ≤ 2 := by
        rw [div_le_iff₀ hL0]; linarith only [hxa, hxb]
      linarith only [this]
    -- Parseval on `u = 2x - n`:
    let u : Vec3 := ⟨2 * x.x - n.x, 2 * x.y - n.y, 2 * x.z - n.z⟩
    have hu_sq : u.normSq = L - 4 * n.dot (x - a) := by
      simp only [u, n, L, sqDist, Vec3.normSq, Vec3.dot, sub_x, sub_y, sub_z] at ha hb hx ⊢
      nlinarith only [ha, hb, hx]
    have hwu : w.dot u = 2 * w.dot (x - a) := by
      simp only [u, w, n, ba, Vec3.cross, Vec3.dot, sub_x, sub_y, sub_z]; ring
    have hnu : n.dot u = 2 * n.dot (x - a) := by
      have hid : n.dot u - 2 * n.dot (x - a) = -n.dot ba := by
        simp only [u, n, ba, Vec3.dot, sub_x, sub_y, sub_z]; ring
      rw [hnp] at hid; linarith only [hid]
    have hbau : ba.dot u = sqDist a x - sqDist b x := by
      simp only [u, ba, n, sqDist, Vec3.dot, Vec3.normSq, sub_x, sub_y, sub_z] at ha hb ⊢
      nlinarith only [ha, hb]
    have hpars :
        L * M ^ 2 * (L - 4 * n.dot (x - a)) =
          M ^ 2 * (sqDist a x - sqDist b x) ^ 2 +
          4 * L * n.dot (x - a) ^ 2 + 4 * w.dot (x - a) ^ 2 := by
      have hid :
          ba.normSq * n.normSq * u.normSq -
            (n.normSq * ba.dot u ^ 2 + ba.normSq * n.dot u ^ 2 + w.dot u ^ 2) =
          n.dot ba * (n.dot ba * u.normSq - 2 * ba.dot u * n.dot u) := by
        simp only [w, Vec3.cross, Vec3.dot, Vec3.normSq]; ring
      rw [hnp, zero_mul, hba2, hn2, ← hM2, hu_sq, hbau, hnu, hwu] at hid
      linarith only [hid]
    have htop_eq : 1 - Zx - ε * (Yx ^ 2 + Zx ^ 2) = (sqDist a x - sqDist b x) ^ 2 / L ^ 2 := by
      dsimp [Yx, Zx, ε]
      field_simp [hL0.ne', hsL.ne', hM.ne']
      rw [hsL2]
      linear_combination L * hpars
    have hZx_top : Zx + ε * (Yx ^ 2 + Zx ^ 2) ≤ 1 := by
      have hnn : 0 ≤ (sqDist a x - sqDist b x) ^ 2 / L ^ 2 := by positivity
      linarith only [htop_eq, hnn]
    have hZx_bot : -2 * Zx - Zx ^ 2 / 4 ≤ ε * (Yx ^ 2 + Zx ^ 2) := by
      have hsum_x : sqDist a x + sqDist b x = L * (2 - Zx) / 2 := by
        have := hZx_eq
        field_simp [hL0.ne'] at this
        linarith only [this]
      have hdiff1 : sqDist a x - sqDist b x ≤ L * (1 + Zx / 2) := by
        linarith only [hxa, hsum_x]
      have hdiff2 : -(L * (1 + Zx / 2)) ≤ sqDist a x - sqDist b x := by
        linarith only [hxb, hsum_x]
      have hdiff_sq : (sqDist a x - sqDist b x) ^ 2 ≤ (L * (1 + Zx / 2)) ^ 2 := by
        nlinarith only [hdiff1, hdiff2]
      have hdiv_sq : (sqDist a x - sqDist b x) ^ 2 / L ^ 2 ≤ (1 + Zx / 2) ^ 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hL0)]
        have : (1 + Zx / 2) ^ 2 * L ^ 2 = (L * (1 + Zx / 2)) ^ 2 := by ring
        linarith only [hdiff_sq, this]
      linarith only [htop_eq, hdiv_sq]
    exact ⟨hZx_lo, hZx_top, hZx_bot⟩
  have hlc := hlens c hc hca hcb
  have hld := hlens d hd hda hdb
  have hcd_bd : ε * ((Yc - Yd) ^ 2 + (Zc - Zd) ^ 2) ≤ 4 := by
    have hdiff_w : w.dot (c - a) - w.dot (d - a) = w.dot (c - d) := by
      simp only [Vec3.dot, sub_x, sub_y, sub_z]; ring
    have hdiff_n : n.dot (c - a) - n.dot (d - a) = n.dot (c - d) := by
      simp only [Vec3.dot, sub_x, sub_y, sub_z]; ring
    have hY : Yc - Yd = 4 * w.dot (c - d) / (L * sL) := by
      dsimp [Yc, Yd]; rw [← sub_div, ← mul_sub, hdiff_w]
    have hZ : Zc - Zd = 4 * n.dot (c - d) / L := by
      dsimp [Zc, Zd]; rw [← sub_div, ← mul_sub, hdiff_n]
    have hcd_sq : (Yc - Yd) ^ 2 + (Zc - Zd) ^ 2 = (ba.cross (c - d)).normSq / (sL * H) ^ 2 := by
      rw [hY, hZ]; exact hsq_rad (c - d)
    have hcr_le : (ba.cross (c - d)).normSq ≤ L ^ 2 := by
      have hcr := cross_normSq ba (c - d)
      have hcd' : (c - d).normSq ≤ L := by
        have : (c - d).normSq = sqDist c d := by
          simp only [sqDist, Vec3.normSq, sub_x, sub_y, sub_z]; ring
        rw [this]; exact hcd
      have h1 : (ba.cross (c - d)).normSq ≤ ba.normSq * (c - d).normSq := by
        linarith only [hcr, sq_nonneg (ba.dot (c - d))]
      rw [hba2] at h1
      nlinarith only [h1, hcd', hL0]
    have hlhs : ε * ((Yc - Yd) ^ 2 + (Zc - Zd) ^ 2) = 4 * (ba.cross (c - d)).normSq / L ^ 2 := by
      rw [hcd_sq]; dsimp [ε, H]
      field_simp [hL0.ne', hsL.ne', hM.ne']
      rw [hsL2]; ring
    rw [hlhs, div_le_iff₀ (sq_pos_of_pos hL0)]
    linarith only [hcr_le]
  -- Apply the 2D lens theorem!
  have h2d := diam100_2d hε0 hε4 hlc.1 hld.1 hlc.2.1 hld.2.1 hlc.2.2 hld.2.2 hcd_bd
  have hA : 0 ≤ tetDoubleArea a b c d := tetDoubleArea_nonneg a b c d
  rcases hA.eq_or_lt with hA0 | hApos
  · change 100 * M * (tetDet a b c d ^ 2 / tetDoubleArea a b c d ^ 3) ≤ sL
    rw [← hA0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, mul_zero]
    exact hsL.le
  · have hcube :
        (Real.sqrt (Yc ^ 2 + Zc ^ 2) + Real.sqrt (Yd ^ 2 + Zd ^ 2) +
          Real.sqrt ((Yc - Yd) ^ 2 + (Zc - Zd) ^ 2)) ^ 3 ≤
          (tetDoubleArea a b c d / (sL * H)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hS_le 3
    have h25 : 25 * (Yc * Zd - Yd * Zc) ^ 2 ≤ (tetDoubleArea a b c d / (sL * H)) ^ 3 :=
      h2d.trans hcube
    change 100 * M * (tetDet a b c d ^ 2 / tetDoubleArea a b c d ^ 3) ≤ sL
    rw [hD_eq]
    have hmul : 100 * M * ((sL * H ^ 2 * (Yc * Zd - Yd * Zc)) ^ 2 / tetDoubleArea a b c d ^ 3) =
        (4 * M * H / sL) *
          (25 * (Yc * Zd - Yd * Zc) ^ 2 * (sL * H) ^ 3 / tetDoubleArea a b c d ^ 3) := by
      field_simp [hsL.ne', hH.ne', hApos.ne']; ring
    have hpref : 4 * M * H / sL = sL := by
      dsimp [H]; field_simp [hM.ne', hsL.ne']; exact hsL2.symm
    have hfrac : 25 * (Yc * Zd - Yd * Zc) ^ 2 * (sL * H) ^ 3 / tetDoubleArea a b c d ^ 3 ≤ 1 := by
      rw [div_le_one (pow_pos hApos 3)]
      have h1 := mul_le_mul_of_nonneg_right h25 (pow_nonneg (by positivity : 0 ≤ sL * H) 3)
      have h2 : (tetDoubleArea a b c d / (sL * H)) ^ 3 * (sL * H) ^ 3 =
          tetDoubleArea a b c d ^ 3 := by
        rw [div_pow]; field_simp [hsL.ne', hH.ne']
      linarith only [h1, h2]
    rw [hmul, hpref]
    nlinarith only [hfrac, hsL]

end Protect4
