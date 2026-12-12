import Protect4.Sphericity
import Protect4.GramScore
import Protect4.FiveDimChart
import Protect4.Continuity

/-!
# Exact Degree-8 Pure-Scalar 5-Square SOS Certificate (`6 → 4` Reduction)

This module formalizes the exact `ℚ(√3)` 5-square edge-sum-of-squares certificate
(`DEG8_PURE_SCALAR_5SQ_SUPER_CHAMPION`, max polynomial degree 8 in pairwise dot products):

* 3 cheap degree-`≤ 7` antisymmetric pseudoscalar squares (`Ep_odd_d2`, weights `w1, w2, w3 > 0`),
* 2 degree-`≤ 8` symmetric scalar squares (`Es_sym_d4`, weights `w4, w5 > 0`).

Using the factored 2-square formula over the 6 unordered pairs of a 4-tuple `(a, b, c, d)`,
we prove:
1. `w1_pos` .. `w5_pos` (strict positivity of all 5 exact `ℚ(√3)` weights),
2. `sum_phi4_le_oct` (exact 6-to-4 reduction `∑ t ∈ fourLabels, phi4 ... ≤ 6 / (2 + √3) ^ 3`),
3. `phi4_eq_of_dot_eq` (exact `O(3)` invariance, including improper reflections),
4. `phi4_perm` (exact `S_4` permutation invariance),
5. `phi4_T1_eq` and `phi4_T0_eq` (exact kernel-verified octahedral values at `T_1` and `T_0`).
-/

namespace Protect4

/-! ### 1. Exact Octahedral Constant and `ℚ(√3)` Weights -/

/-- Exact octahedral six-point score `6 / (2 + √3)^3 = 156 - 90√3`. -/
lemma octConst_eq : 6 / (2 + Real.sqrt 3) ^ 3 = 156 - 90 * Real.sqrt 3 := by
  have hpos : (0 : ℝ) < 2 + Real.sqrt 3 := by positivity
  have hne : (2 + Real.sqrt 3) ^ 3 ≠ 0 := by positivity
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [div_eq_iff hne]
  have hcube : (2 + Real.sqrt 3) ^ 3 = 26 + 15 * Real.sqrt 3 := by
    calc (2 + Real.sqrt 3) ^ 3
        = 8 + 12 * Real.sqrt 3 + 6 * Real.sqrt 3 ^ 2 + Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 26 + 15 * Real.sqrt 3 := by rw [hs3]; ring
  rw [hcube]
  calc (6 : ℝ)
      = 156 * 26 - 90 * 15 * Real.sqrt 3 ^ 2 := by rw [hs3]; norm_num
    _ = (156 - 90 * Real.sqrt 3) * (26 + 15 * Real.sqrt 3) := by ring

/-- Exact positive weight `w1 ∈ ℚ(√3)` for the 1st `Ep_odd_d2` square. -/
noncomputable def w1 : ℝ :=
  (14441604286383333 : ℝ) / 117963139750000000000 -
    (10672143 : ℝ) / 150992818880 * Real.sqrt 3

/-- Exact positive rational weight `w2` for the 2nd `Ep_odd_d2` square. -/
noncomputable def w2 : ℝ := (417 : ℝ) / 1000000000000

/-- Exact positive weight `w3 ∈ ℚ(√3)` for the 3rd `Ep_odd_d2` square. -/
noncomputable def w3 : ℝ :=
  -((2669332187876313 : ℝ) / 7217257000000000000) +
    (98633 : ℝ) / 461904448 * Real.sqrt 3

/-- Exact positive weight `w4 ∈ ℚ(√3)` for the 1st `Es_sym_d4` square. -/
noncomputable def w4 : ℝ :=
  (48749998317 : ℝ) / 5569600000000000 -
    (9 : ℝ) / 1782272 * Real.sqrt 3

/-- Exact positive rational weight `w5` for the 2nd `Es_sym_d4` square. -/
noncomputable def w5 : ℝ := (187 : ℝ) / 100000000000

private lemma sub_mul_sqrt3_pos {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hsq : 3 * b ^ 2 < a ^ 2) : 0 < a - b * Real.sqrt 3 := by
  have h1 : (b * Real.sqrt 3) ^ 2 = 3 * b ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  have h2 : 0 ≤ b * Real.sqrt 3 := mul_nonneg hb (Real.sqrt_nonneg 3)
  nlinarith only [ha, h1, h2, hsq]

private lemma neg_add_mul_sqrt3_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hsq : a ^ 2 < 3 * b ^ 2) : 0 < -a + b * Real.sqrt 3 := by
  have h1 : (b * Real.sqrt 3) ^ 2 = 3 * b ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  have h2 : 0 ≤ b * Real.sqrt 3 := mul_nonneg hb.le (Real.sqrt_nonneg 3)
  nlinarith only [ha, h1, h2, hsq]

theorem w1_pos : 0 < w1 :=
  sub_mul_sqrt3_pos (by norm_num) (by norm_num) (by norm_num)

theorem w2_pos : 0 < w2 := by
  unfold w2; norm_num

theorem w3_pos : 0 < w3 :=
  neg_add_mul_sqrt3_pos (by norm_num) (by norm_num) (by norm_num)

theorem w4_pos : 0 < w4 :=
  sub_mul_sqrt3_pos (by norm_num) (by norm_num) (by norm_num)

theorem w5_pos : 0 < w5 := by
  unfold w5; norm_num

/-! ### 2. Factored 2-Square Pair Contributions & Polynomial Building Blocks -/

/-- Factored 2-square pair contribution for an unordered pair `(p, q)` with
edge term `E` and third-vertex terms `Tc, Td`:
`(E + 2*(Tc + Td))^2 * (1/3) - (Tc - Td)^2 * (2/3)`. -/
noncomputable def pairTerm (E Tc Td : ℝ) : ℝ :=
  (E + 2 * (Tc + Td)) ^ 2 * (1 / 3) - (Tc - Td) ^ 2 * (2 / 3)

/-- Factored 2-square pair contribution for `Ep_odd_d2` (`E = 0`):
`(Tc + Td)^2 * (4/3) - (Tc - Td)^2 * (2/3)`. -/
noncomputable def pairTermOdd (Tc Td : ℝ) : ℝ :=
  (Tc + Td) ^ 2 * (4 / 3) - (Tc - Td) ^ 2 * (2 / 3)

lemma pairTerm_zero (Tc Td : ℝ) : pairTerm 0 Tc Td = pairTermOdd Tc Td := by
  unfold pairTerm pairTermOdd; ring

lemma pairTerm_comm_cd (E Tc Td : ℝ) : pairTerm E Td Tc = pairTerm E Tc Td := by
  unfold pairTerm; ring

lemma pairTerm_zero_neg (Tc Td : ℝ) : pairTerm 0 (-Tc) (-Td) = pairTerm 0 Tc Td := by
  unfold pairTerm; ring

/-- Sum of `pairTerm` over the 6 unordered pairs of `(a, b, c, d)`. -/
noncomputable def quadSum (E : Vec3 → Vec3 → ℝ) (T : Vec3 → Vec3 → Vec3 → ℝ) (a b c d : Vec3) : ℝ :=
  pairTerm (E a b) (T a b c) (T a b d) +
  pairTerm (E a c) (T a c b) (T a c d) +
  pairTerm (E a d) (T a d b) (T a d c) +
  pairTerm (E b c) (T b c a) (T b c d) +
  pairTerm (E b d) (T b d a) (T b d c) +
  pairTerm (E c d) (T c d a) (T c d b)

/-- Sum of `pairTermOdd` over the 6 unordered pairs of `(a, b, c, d)`. -/
noncomputable def quadSumOdd (T : Vec3 → Vec3 → Vec3 → ℝ) (a b c d : Vec3) : ℝ :=
  pairTermOdd (T a b c) (T a b d) +
  pairTermOdd (T a c b) (T a c d) +
  pairTermOdd (T a d b) (T a d c) +
  pairTermOdd (T b c a) (T b c d) +
  pairTermOdd (T b d a) (T b d c) +
  pairTermOdd (T c d a) (T c d b)

lemma quadSum_zero_eq_quadSumOdd (T : Vec3 → Vec3 → Vec3 → ℝ) (a b c d : Vec3) :
    quadSum (fun _ _ => 0) T a b c d = quadSumOdd T a b c d := by
  simp only [quadSum, quadSumOdd, pairTerm_zero]

/-- Degree-2 multiplier `g_1(tij, tik, tjk)` for the 1st `Ep_odd_d2` square. -/
def gOdd1 (tij tik tjk : ℝ) : ℝ :=
  205 + 168 * tij - 270 * (tik + tjk) - 500 * (tik * tjk) +
    457 * (tij * (tik + tjk)) + 47 * tij ^ 2

/-- Degree-2 multiplier `g_2(tij, tik, tjk)` for the 2nd `Ep_odd_d2` square. -/
def gOdd2 (tij tik tjk : ℝ) : ℝ :=
  49 + 21 * tij - 295 * (tik + tjk) + 500 * (tik * tjk) +
    334 * (tij * (tik + tjk)) + 88 * tij ^ 2

/-- Degree-2 multiplier `g_3(tij, tik, tjk)` for the 3rd `Ep_odd_d2` square. -/
def gOdd3 (tij tik tjk : ℝ) : ℝ :=
  111 + 500 * tij - 167 * (tik + tjk) + 32 * (tik * tjk) -
    333 * (tij * (tik + tjk)) + 342 * tij ^ 2

/-- Pure-edge polynomial `f_4(t)` for the 1st `Es_sym_d4` square. -/
def fSym4 (t : ℝ) : ℝ :=
  -1056 - 56 * t + 921 * t ^ 2 - 79 * t ^ 3

/-- Pure-edge polynomial `f_5(t)` for the 2nd `Es_sym_d4` square. -/
def fSym5 (t : ℝ) : ℝ :=
  -36 - 12 * t - 12 * t ^ 2 - 36 * t ^ 3

lemma fSym4_eq_basis (t : ℝ) :
    fSym4 t = 136 * (-2 * (1 + t)) - 79 * (t ^ 2 * (t + 1)) +
      108 * (2 * (1 + t)) + 500 * (-2 * (1 - t ^ 2)) := by
  unfold fSym4; ring

lemma fSym5_eq_basis (t : ℝ) :
    fSym5 t = 45 * (-2 * (1 + t)) - 36 * (t ^ 2 * (t + 1)) +
      39 * (2 * (1 + t)) + 12 * (-2 * (1 - t ^ 2)) := by
  unfold fSym5; ring

/-- Third-vertex degree-4 polynomial `h_4(tij, tik, tjk, D2)` for the 1st `Es_sym_d4` square. -/
def hSym4 (tij tik tjk D2 : ℝ) : ℝ :=
  136 * (tik ^ 2 + tjk ^ 2) + 11 * (tij * (tik + tjk)) + 108 * (tik ^ 3 + tjk ^ 3) -
    30 * (tij * (tik ^ 2 + tjk ^ 2)) - 69 * (tik ^ 2 * tjk + tik * tjk ^ 2) +
    181 * (tij * tik * tjk) + 500 * D2 - 206 * (tik ^ 2 * tjk ^ 2) +
    179 * ((tik + tjk) * D2) + 38 * (tij * D2) + 24 * (tij * (tik ^ 3 + tjk ^ 3)) -
    133 * (tij ^ 2 * (tik ^ 2 + tjk ^ 2)) + 120 * (tij ^ 2 * (tik * tjk))

/-- Third-vertex degree-4 polynomial `h_5(tij, tik, tjk, D2)` for the 2nd `Es_sym_d4` square. -/
def hSym5 (tij tik tjk D2 : ℝ) : ℝ :=
  45 * (tik ^ 2 + tjk ^ 2) - 81 * (tij * (tik + tjk)) + 39 * (tik ^ 3 + tjk ^ 3) +
    277 * (tij * (tik ^ 2 + tjk ^ 2)) + 27 * (tik ^ 2 * tjk + tik * tjk ^ 2) +
    188 * (tij * tik * tjk) + 12 * D2 - (tik ^ 2 * tjk ^ 2) +
    108 * ((tik + tjk) * D2) - 497 * (tij * D2) - 110 * (tij * (tik ^ 3 + tjk ^ 3)) -
    149 * (tij ^ 2 * (tik ^ 2 + tjk ^ 2)) - 500 * (tij ^ 2 * (tik * tjk))

/-- Edge/triangle functions for the 5 SOS squares. -/
def T1Odd (p q r : Vec3) : ℝ := gOdd1 (p.dot q) (p.dot r) (q.dot r) * det3 p q r
def T2Odd (p q r : Vec3) : ℝ := gOdd2 (p.dot q) (p.dot r) (q.dot r) * det3 p q r
def T3Odd (p q r : Vec3) : ℝ := gOdd3 (p.dot q) (p.dot r) (q.dot r) * det3 p q r

def E4Sym (p q : Vec3) : ℝ := fSym4 (p.dot q)
def T4Sym (p q r : Vec3) : ℝ := hSym4 (p.dot q) (p.dot r) (q.dot r) (det3 p q r ^ 2)

def E5Sym (p q : Vec3) : ℝ := fSym5 (p.dot q)
def T5Sym (p q r : Vec3) : ℝ := hSym5 (p.dot q) (p.dot r) (q.dot r) (det3 p q r ^ 2)

/-- The 5 four-tuple SOS summands `h1 .. h5`. -/
noncomputable def h1 (a b c d : Vec3) : ℝ := quadSumOdd T1Odd a b c d
noncomputable def h2 (a b c d : Vec3) : ℝ := quadSumOdd T2Odd a b c d
noncomputable def h3 (a b c d : Vec3) : ℝ := quadSumOdd T3Odd a b c d
noncomputable def h4 (a b c d : Vec3) : ℝ := quadSum E4Sym T4Sym a b c d
noncomputable def h5 (a b c d : Vec3) : ℝ := quadSum E5Sym T5Sym a b c d

/-- The degree-8 four-point polynomial upper separator `phi4`. -/
noncomputable def phi4 (a b c d : Vec3) : ℝ :=
  (6 / (2 + Real.sqrt 3) ^ 3) / 15 -
    (w1 * h1 a b c d + w2 * h2 a b c d + w3 * h3 a b c d + w4 * h4 a b c d + w5 * h5 a b c d)

/-! ### 3. General 6-to-4 Combinatorial SOS Identity & Main Inequality -/

/-- Exact 6-point combinatorial identity for a single edge `(i, j)` with remaining
4 vertices contributing `t1, t2, t3, t4`: summing `pairTerm` over all 6 pairs
of the remaining 4 vertices yields `2 * (E + t1 + t2 + t3 + t4)^2`. -/
private lemma pair6_sum_eq (E t1 t2 t3 t4 : ℝ) :
    pairTerm E t1 t2 + pairTerm E t1 t3 + pairTerm E t1 t4 +
    pairTerm E t2 t3 + pairTerm E t2 t4 + pairTerm E t3 t4 =
      2 * (E + t1 + t2 + t3 + t4) ^ 2 := by
  unfold pairTerm; ring

/-- Universal 6-to-4 combinatorial SOS identity: for ANY pair function `E` and
third-vertex function `T`, summing `quadSum E T` over the 15 four-subsets in `fourLabels`
equals twice the sum of squares over all 15 unordered pairs `i < j` in `Fin 6`. -/
theorem sum_fourLabels_quadSum (E : Vec3 → Vec3 → ℝ) (T : Vec3 → Vec3 → Vec3 → ℝ)
    (x : Fin 6 → Vec3) :
    ∑ t ∈ fourLabels, quadSum E T (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) =
      2 * ((E (x 0) (x 1) + T (x 0) (x 1) (x 2) + T (x 0) (x 1) (x 3) +
              T (x 0) (x 1) (x 4) + T (x 0) (x 1) (x 5)) ^ 2 +
           (E (x 0) (x 2) + T (x 0) (x 2) (x 1) + T (x 0) (x 2) (x 3) +
              T (x 0) (x 2) (x 4) + T (x 0) (x 2) (x 5)) ^ 2 +
           (E (x 0) (x 3) + T (x 0) (x 3) (x 1) + T (x 0) (x 3) (x 2) +
              T (x 0) (x 3) (x 4) + T (x 0) (x 3) (x 5)) ^ 2 +
           (E (x 0) (x 4) + T (x 0) (x 4) (x 1) + T (x 0) (x 4) (x 2) +
              T (x 0) (x 4) (x 3) + T (x 0) (x 4) (x 5)) ^ 2 +
           (E (x 0) (x 5) + T (x 0) (x 5) (x 1) + T (x 0) (x 5) (x 2) +
              T (x 0) (x 5) (x 3) + T (x 0) (x 5) (x 4)) ^ 2 +
           (E (x 1) (x 2) + T (x 1) (x 2) (x 0) + T (x 1) (x 2) (x 3) +
              T (x 1) (x 2) (x 4) + T (x 1) (x 2) (x 5)) ^ 2 +
           (E (x 1) (x 3) + T (x 1) (x 3) (x 0) + T (x 1) (x 3) (x 2) +
              T (x 1) (x 3) (x 4) + T (x 1) (x 3) (x 5)) ^ 2 +
           (E (x 1) (x 4) + T (x 1) (x 4) (x 0) + T (x 1) (x 4) (x 2) +
              T (x 1) (x 4) (x 3) + T (x 1) (x 4) (x 5)) ^ 2 +
           (E (x 1) (x 5) + T (x 1) (x 5) (x 0) + T (x 1) (x 5) (x 2) +
              T (x 1) (x 5) (x 3) + T (x 1) (x 5) (x 4)) ^ 2 +
           (E (x 2) (x 3) + T (x 2) (x 3) (x 0) + T (x 2) (x 3) (x 1) +
              T (x 2) (x 3) (x 4) + T (x 2) (x 3) (x 5)) ^ 2 +
           (E (x 2) (x 4) + T (x 2) (x 4) (x 0) + T (x 2) (x 4) (x 1) +
              T (x 2) (x 4) (x 3) + T (x 2) (x 4) (x 5)) ^ 2 +
           (E (x 2) (x 5) + T (x 2) (x 5) (x 0) + T (x 2) (x 5) (x 1) +
              T (x 2) (x 5) (x 3) + T (x 2) (x 5) (x 4)) ^ 2 +
           (E (x 3) (x 4) + T (x 3) (x 4) (x 0) + T (x 3) (x 4) (x 1) +
              T (x 3) (x 4) (x 2) + T (x 3) (x 4) (x 5)) ^ 2 +
           (E (x 3) (x 5) + T (x 3) (x 5) (x 0) + T (x 3) (x 5) (x 1) +
              T (x 3) (x 5) (x 2) + T (x 3) (x 5) (x 4)) ^ 2 +
           (E (x 4) (x 5) + T (x 4) (x 5) (x 0) + T (x 4) (x 5) (x 1) +
              T (x 4) (x 5) (x 2) + T (x 4) (x 5) (x 3)) ^ 2) := by
  rw [fourLabels_eq]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  dsimp only [quadSum]
  have h01 := pair6_sum_eq (E (x 0) (x 1)) (T (x 0) (x 1) (x 2)) (T (x 0) (x 1) (x 3))
    (T (x 0) (x 1) (x 4)) (T (x 0) (x 1) (x 5))
  have h02 := pair6_sum_eq (E (x 0) (x 2)) (T (x 0) (x 2) (x 1)) (T (x 0) (x 2) (x 3))
    (T (x 0) (x 2) (x 4)) (T (x 0) (x 2) (x 5))
  have h03 := pair6_sum_eq (E (x 0) (x 3)) (T (x 0) (x 3) (x 1)) (T (x 0) (x 3) (x 2))
    (T (x 0) (x 3) (x 4)) (T (x 0) (x 3) (x 5))
  have h04 := pair6_sum_eq (E (x 0) (x 4)) (T (x 0) (x 4) (x 1)) (T (x 0) (x 4) (x 2))
    (T (x 0) (x 4) (x 3)) (T (x 0) (x 4) (x 5))
  have h05 := pair6_sum_eq (E (x 0) (x 5)) (T (x 0) (x 5) (x 1)) (T (x 0) (x 5) (x 2))
    (T (x 0) (x 5) (x 3)) (T (x 0) (x 5) (x 4))
  have h12 := pair6_sum_eq (E (x 1) (x 2)) (T (x 1) (x 2) (x 0)) (T (x 1) (x 2) (x 3))
    (T (x 1) (x 2) (x 4)) (T (x 1) (x 2) (x 5))
  have h13 := pair6_sum_eq (E (x 1) (x 3)) (T (x 1) (x 3) (x 0)) (T (x 1) (x 3) (x 2))
    (T (x 1) (x 3) (x 4)) (T (x 1) (x 3) (x 5))
  have h14 := pair6_sum_eq (E (x 1) (x 4)) (T (x 1) (x 4) (x 0)) (T (x 1) (x 4) (x 2))
    (T (x 1) (x 4) (x 3)) (T (x 1) (x 4) (x 5))
  have h15 := pair6_sum_eq (E (x 1) (x 5)) (T (x 1) (x 5) (x 0)) (T (x 1) (x 5) (x 2))
    (T (x 1) (x 5) (x 3)) (T (x 1) (x 5) (x 4))
  have h23 := pair6_sum_eq (E (x 2) (x 3)) (T (x 2) (x 3) (x 0)) (T (x 2) (x 3) (x 1))
    (T (x 2) (x 3) (x 4)) (T (x 2) (x 3) (x 5))
  have h24 := pair6_sum_eq (E (x 2) (x 4)) (T (x 2) (x 4) (x 0)) (T (x 2) (x 4) (x 1))
    (T (x 2) (x 4) (x 3)) (T (x 2) (x 4) (x 5))
  have h25 := pair6_sum_eq (E (x 2) (x 5)) (T (x 2) (x 5) (x 0)) (T (x 2) (x 5) (x 1))
    (T (x 2) (x 5) (x 3)) (T (x 2) (x 5) (x 4))
  have h34 := pair6_sum_eq (E (x 3) (x 4)) (T (x 3) (x 4) (x 0)) (T (x 3) (x 4) (x 1))
    (T (x 3) (x 4) (x 2)) (T (x 3) (x 4) (x 5))
  have h35 := pair6_sum_eq (E (x 3) (x 5)) (T (x 3) (x 5) (x 0)) (T (x 3) (x 5) (x 1))
    (T (x 3) (x 5) (x 2)) (T (x 3) (x 5) (x 4))
  have h45 := pair6_sum_eq (E (x 4) (x 5)) (T (x 4) (x 5) (x 0)) (T (x 4) (x 5) (x 1))
    (T (x 4) (x 5) (x 2)) (T (x 4) (x 5) (x 3))
  linarith only [h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]

theorem sum_fourLabels_quadSum_nonneg (E : Vec3 → Vec3 → ℝ) (T : Vec3 → Vec3 → Vec3 → ℝ)
    (x : Fin 6 → Vec3) :
    0 ≤ ∑ t ∈ fourLabels, quadSum E T (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) := by
  rw [sum_fourLabels_quadSum]
  positivity

theorem sum_fourLabels_quadSumOdd_nonneg (T : Vec3 → Vec3 → Vec3 → ℝ) (x : Fin 6 → Vec3) :
    0 ≤ ∑ t ∈ fourLabels, quadSumOdd T (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) := by
  simpa only [quadSum_zero_eq_quadSumOdd] using
    sum_fourLabels_quadSum_nonneg (fun _ _ => 0) T x

lemma card_fourLabels : fourLabels.card = 15 := by
  rw [fourLabels_eq]
  decide

/-- **Main 6-to-4 SOS Reduction Theorem**: for any six points in `ℝ³`,
the sum of `phi4` over all 15 four-subsets is bounded above by the octahedral score
`6 / (2 + √3)^3`. -/
theorem sum_phi4_le_oct (x : Fin 6 → Vec3) :
    ∑ t ∈ fourLabels, phi4 (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) ≤
      6 / (2 + Real.sqrt 3) ^ 3 := by
  have h1nn : 0 ≤ ∑ t ∈ fourLabels, h1 (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) :=
    sum_fourLabels_quadSumOdd_nonneg T1Odd x
  have h2nn : 0 ≤ ∑ t ∈ fourLabels, h2 (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) :=
    sum_fourLabels_quadSumOdd_nonneg T2Odd x
  have h3nn : 0 ≤ ∑ t ∈ fourLabels, h3 (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) :=
    sum_fourLabels_quadSumOdd_nonneg T3Odd x
  have h4nn : 0 ≤ ∑ t ∈ fourLabels, h4 (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) :=
    sum_fourLabels_quadSum_nonneg E4Sym T4Sym x
  have h5nn : 0 ≤ ∑ t ∈ fourLabels, h5 (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) :=
    sum_fourLabels_quadSum_nonneg E5Sym T5Sym x
  have hsum :
      ∑ t ∈ fourLabels, phi4 (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) =
        6 / (2 + Real.sqrt 3) ^ 3 -
          (w1 * ∑ t ∈ fourLabels, h1 (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) +
           w2 * ∑ t ∈ fourLabels, h2 (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) +
           w3 * ∑ t ∈ fourLabels, h3 (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) +
           w4 * ∑ t ∈ fourLabels, h4 (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) +
           w5 * ∑ t ∈ fourLabels, h5 (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2)) := by
    simp only [phi4, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, card_fourLabels, nsmul_eq_mul]
    ring
  rw [hsum]
  have hp1 : 0 ≤ w1 * ∑ t ∈ fourLabels, h1 (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) :=
    mul_nonneg w1_pos.le h1nn
  have hp2 : 0 ≤ w2 * ∑ t ∈ fourLabels, h2 (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) :=
    mul_nonneg w2_pos.le h2nn
  have hp3 : 0 ≤ w3 * ∑ t ∈ fourLabels, h3 (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) :=
    mul_nonneg w3_pos.le h3nn
  have hp4 : 0 ≤ w4 * ∑ t ∈ fourLabels, h4 (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) :=
    mul_nonneg w4_pos.le h4nn
  have hp5 : 0 ≤ w5 * ∑ t ∈ fourLabels, h5 (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) :=
    mul_nonneg w5_pos.le h5nn
  linarith only [hp1, hp2, hp3, hp4, hp5]

/-! ### 4. Exact `O(3)` Invariance (Including Improper Reflections) -/

/-- Binet–Cauchy Gram-product identity for `det3 p q r * det3 p q s`. -/
lemma det3_mul_det3 (p q r s : Vec3) :
    det3 p q r * det3 p q s =
      p.normSq * q.normSq * r.dot s +
      p.dot q * q.dot r * p.dot s +
      p.dot q * p.dot r * q.dot s -
      p.normSq * q.dot r * q.dot s -
      q.normSq * p.dot r * p.dot s -
      (p.dot q) ^ 2 * r.dot s := by
  simp only [det3, Vec3.normSq, Vec3.dot]
  ring

private lemma pairTermOdd_mul_expand (g1 d1 g2 d2 : ℝ) :
    pairTermOdd (g1 * d1) (g2 * d2) =
      (2 / 3) * g1 ^ 2 * (d1 * d1) + (2 / 3) * g2 ^ 2 * (d2 * d2) +
        4 * g1 * g2 * (d1 * d2) := by
  unfold pairTermOdd; ring

private lemma pairTermOdd_eq_of_dot_eq (g : ℝ → ℝ → ℝ → ℝ)
    {p q r s p' q' r' s' : Vec3}
    (hp : p.normSq = 1) (hq : q.normSq = 1) (hr : r.normSq = 1) (hs : s.normSq = 1)
    (hp' : p'.normSq = 1) (hq' : q'.normSq = 1) (hr' : r'.normSq = 1) (hs' : s'.normSq = 1)
    (hpq : p.dot q = p'.dot q') (hpr : p.dot r = p'.dot r') (hps : p.dot s = p'.dot s')
    (hqr : q.dot r = q'.dot r') (hqs : q.dot s = q'.dot s') (hrs : r.dot s = r'.dot s') :
    pairTermOdd (g (p.dot q) (p.dot r) (q.dot r) * det3 p q r)
      (g (p.dot q) (p.dot s) (q.dot s) * det3 p q s) =
    pairTermOdd (g (p'.dot q') (p'.dot r') (q'.dot r') * det3 p' q' r')
      (g (p'.dot q') (p'.dot s') (q'.dot s') * det3 p' q' s') := by
  have hrr : r.dot r = r'.dot r' := by
    simp only [Vec3.dot, Vec3.normSq] at hr hr' ⊢; nlinarith only [hr, hr']
  have hss : s.dot s = s'.dot s' := by
    simp only [Vec3.dot, Vec3.normSq] at hs hs' ⊢; nlinarith only [hs, hs']
  rw [pairTermOdd_mul_expand, pairTermOdd_mul_expand]
  rw [det3_mul_det3 p q r r, det3_mul_det3 p q s s, det3_mul_det3 p q r s,
      det3_mul_det3 p' q' r' r', det3_mul_det3 p' q' s' s', det3_mul_det3 p' q' r' s']
  rw [hp, hq, hp', hq', hpq, hpr, hps, hqr, hqs, hrs, hrr, hss]

private lemma pairTermSym_eq_of_dot_eq (f : ℝ → ℝ) (h : ℝ → ℝ → ℝ → ℝ → ℝ)
    {p q r s p' q' r' s' : Vec3}
    (hp : p.normSq = 1) (hq : q.normSq = 1) (hr : r.normSq = 1) (hs : s.normSq = 1)
    (hp' : p'.normSq = 1) (hq' : q'.normSq = 1) (hr' : r'.normSq = 1) (hs' : s'.normSq = 1)
    (hpq : p.dot q = p'.dot q') (hpr : p.dot r = p'.dot r') (hps : p.dot s = p'.dot s')
    (hqr : q.dot r = q'.dot r') (hqs : q.dot s = q'.dot s') :
    pairTerm (f (p.dot q))
      (h (p.dot q) (p.dot r) (q.dot r) (det3 p q r ^ 2))
      (h (p.dot q) (p.dot s) (q.dot s) (det3 p q s ^ 2)) =
    pairTerm (f (p'.dot q'))
      (h (p'.dot q') (p'.dot r') (q'.dot r') (det3 p' q' r' ^ 2))
      (h (p'.dot q') (p'.dot s') (q'.dot s') (det3 p' q' s' ^ 2)) := by
  rw [det3_sq_eq_gramDelta hp hq hr, det3_sq_eq_gramDelta hp hq hs,
      det3_sq_eq_gramDelta hp' hq' hr', det3_sq_eq_gramDelta hp' hq' hs']
  rw [hpq, hpr, hps, hqr, hqs]

private lemma quadSumOdd_eq_of_dot_eq (g : ℝ → ℝ → ℝ → ℝ)
    {x y : Fin 4 → Vec3}
    (hx : ∀ i, (x i).normSq = 1) (hy : ∀ i, (y i).normSq = 1)
    (hdot : ∀ i j, (x i).dot (x j) = (y i).dot (y j)) :
    quadSumOdd (fun p q r => g (p.dot q) (p.dot r) (q.dot r) * det3 p q r)
      (x 0) (x 1) (x 2) (x 3) =
    quadSumOdd (fun p q r => g (p.dot q) (p.dot r) (q.dot r) * det3 p q r)
      (y 0) (y 1) (y 2) (y 3) := by
  unfold quadSumOdd
  rw [pairTermOdd_eq_of_dot_eq g (hx 0) (hx 1) (hx 2) (hx 3) (hy 0) (hy 1) (hy 2) (hy 3)
        (hdot 0 1) (hdot 0 2) (hdot 0 3) (hdot 1 2) (hdot 1 3) (hdot 2 3),
      pairTermOdd_eq_of_dot_eq g (hx 0) (hx 2) (hx 1) (hx 3) (hy 0) (hy 2) (hy 1) (hy 3)
        (hdot 0 2) (hdot 0 1) (hdot 0 3) (hdot 2 1) (hdot 2 3) (hdot 1 3),
      pairTermOdd_eq_of_dot_eq g (hx 0) (hx 3) (hx 1) (hx 2) (hy 0) (hy 3) (hy 1) (hy 2)
        (hdot 0 3) (hdot 0 1) (hdot 0 2) (hdot 3 1) (hdot 3 2) (hdot 1 2),
      pairTermOdd_eq_of_dot_eq g (hx 1) (hx 2) (hx 0) (hx 3) (hy 1) (hy 2) (hy 0) (hy 3)
        (hdot 1 2) (hdot 1 0) (hdot 1 3) (hdot 2 0) (hdot 2 3) (hdot 0 3),
      pairTermOdd_eq_of_dot_eq g (hx 1) (hx 3) (hx 0) (hx 2) (hy 1) (hy 3) (hy 0) (hy 2)
        (hdot 1 3) (hdot 1 0) (hdot 1 2) (hdot 3 0) (hdot 3 2) (hdot 0 2),
      pairTermOdd_eq_of_dot_eq g (hx 2) (hx 3) (hx 0) (hx 1) (hy 2) (hy 3) (hy 0) (hy 1)
        (hdot 2 3) (hdot 2 0) (hdot 2 1) (hdot 3 0) (hdot 3 1) (hdot 0 1)]

private lemma quadSumSym_eq_of_dot_eq (f : ℝ → ℝ) (h : ℝ → ℝ → ℝ → ℝ → ℝ)
    {x y : Fin 4 → Vec3}
    (hx : ∀ i, (x i).normSq = 1) (hy : ∀ i, (y i).normSq = 1)
    (hdot : ∀ i j, (x i).dot (x j) = (y i).dot (y j)) :
    quadSum (fun p q => f (p.dot q))
      (fun p q r => h (p.dot q) (p.dot r) (q.dot r) (det3 p q r ^ 2))
      (x 0) (x 1) (x 2) (x 3) =
    quadSum (fun p q => f (p.dot q))
      (fun p q r => h (p.dot q) (p.dot r) (q.dot r) (det3 p q r ^ 2))
      (y 0) (y 1) (y 2) (y 3) := by
  unfold quadSum
  rw [pairTermSym_eq_of_dot_eq f h (hx 0) (hx 1) (hx 2) (hx 3) (hy 0) (hy 1) (hy 2) (hy 3)
        (hdot 0 1) (hdot 0 2) (hdot 0 3) (hdot 1 2) (hdot 1 3),
      pairTermSym_eq_of_dot_eq f h (hx 0) (hx 2) (hx 1) (hx 3) (hy 0) (hy 2) (hy 1) (hy 3)
        (hdot 0 2) (hdot 0 1) (hdot 0 3) (hdot 2 1) (hdot 2 3),
      pairTermSym_eq_of_dot_eq f h (hx 0) (hx 3) (hx 1) (hx 2) (hy 0) (hy 3) (hy 1) (hy 2)
        (hdot 0 3) (hdot 0 1) (hdot 0 2) (hdot 3 1) (hdot 3 2),
      pairTermSym_eq_of_dot_eq f h (hx 1) (hx 2) (hx 0) (hx 3) (hy 1) (hy 2) (hy 0) (hy 3)
        (hdot 1 2) (hdot 1 0) (hdot 1 3) (hdot 2 0) (hdot 2 3),
      pairTermSym_eq_of_dot_eq f h (hx 1) (hx 3) (hx 0) (hx 2) (hy 1) (hy 3) (hy 0) (hy 2)
        (hdot 1 3) (hdot 1 0) (hdot 1 2) (hdot 3 0) (hdot 3 2),
      pairTermSym_eq_of_dot_eq f h (hx 2) (hx 3) (hx 0) (hx 1) (hy 2) (hy 3) (hy 0) (hy 1)
        (hdot 2 3) (hdot 2 0) (hdot 2 1) (hdot 3 0) (hdot 3 1)]

/-- Any two unit-sphere 4-tuples with identical pairwise dot products have the same `phi4`
(exact `O(3)` invariance, including improper reflections `det Q = -1`). -/
theorem phi4_eq_of_dot_eq {x y : Fin 4 → Vec3}
    (hx : ∀ i, (x i).normSq = 1) (hy : ∀ i, (y i).normSq = 1)
    (hdot : ∀ i j, (x i).dot (x j) = (y i).dot (y j)) :
    phi4 (x 0) (x 1) (x 2) (x 3) = phi4 (y 0) (y 1) (y 2) (y 3) := by
  unfold phi4 h1 h2 h3 h4 h5 T1Odd T2Odd T3Odd E4Sym T4Sym E5Sym T5Sym
  rw [quadSumOdd_eq_of_dot_eq gOdd1 hx hy hdot,
      quadSumOdd_eq_of_dot_eq gOdd2 hx hy hdot,
      quadSumOdd_eq_of_dot_eq gOdd3 hx hy hdot,
      quadSumSym_eq_of_dot_eq fSym4 hSym4 hx hy hdot,
      quadSumSym_eq_of_dot_eq fSym5 hSym5 hx hy hdot]

/-! ### 5. Exact `S_4` Permutation Invariance -/

private lemma vdot_comm' (p q : Vec3) : q.dot p = p.dot q := by
  simp only [Vec3.dot]; ring

private lemma det3_swap12 (p q r : Vec3) : det3 q p r = -det3 p q r := by
  simp only [det3]; ring

private lemma quadSum_perm (E : Vec3 → Vec3 → ℝ) (T : Vec3 → Vec3 → Vec3 → ℝ)
    (hswap : ∀ p q r s,
      pairTerm (E q p) (T q p r) (T q p s) = pairTerm (E p q) (T p q r) (T p q s))
    (x : Fin 4 → Vec3) (σ : Equiv.Perm (Fin 4)) :
    quadSum E T (x (σ 0)) (x (σ 1)) (x (σ 2)) (x (σ 3)) =
      quadSum E T (x 0) (x 1) (x 2) (x 3) := by
  apply tetraExpression_perm (quadSum E T)
  · intro a b c d
    unfold quadSum
    rw [hswap a b c d, pairTerm_comm_cd (E c d) (T c d a) (T c d b)]
    ring
  · intro a b c d
    unfold quadSum
    rw [hswap b c a d, pairTerm_comm_cd (E a d) (T a d b) (T a d c)]
    ring
  · intro a b c d
    unfold quadSum
    rw [hswap c d a b, pairTerm_comm_cd (E a b) (T a b c) (T a b d)]
    ring

private lemma quadSumOdd_perm_of_symm (g : ℝ → ℝ → ℝ → ℝ)
    (hg : ∀ t u v, g t v u = g t u v)
    (x : Fin 4 → Vec3) (σ : Equiv.Perm (Fin 4)) :
    quadSumOdd (fun p q r => g (p.dot q) (p.dot r) (q.dot r) * det3 p q r)
      (x (σ 0)) (x (σ 1)) (x (σ 2)) (x (σ 3)) =
    quadSumOdd (fun p q r => g (p.dot q) (p.dot r) (q.dot r) * det3 p q r)
      (x 0) (x 1) (x 2) (x 3) := by
  simp only [← quadSum_zero_eq_quadSumOdd]
  apply quadSum_perm
  intro p q r s
  have hT (u : Vec3) :
      g (q.dot p) (q.dot u) (p.dot u) * det3 q p u =
        -(g (p.dot q) (p.dot u) (q.dot u) * det3 p q u) := by
    rw [vdot_comm' p q, hg, det3_swap12]; ring
  rw [hT r, hT s, pairTerm_zero_neg]

private lemma quadSumSym_perm_of_symm (f : ℝ → ℝ) (h : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hh : ∀ t u v d, h t v u d = h t u v d)
    (x : Fin 4 → Vec3) (σ : Equiv.Perm (Fin 4)) :
    quadSum (fun p q => f (p.dot q))
      (fun p q r => h (p.dot q) (p.dot r) (q.dot r) (det3 p q r ^ 2))
      (x (σ 0)) (x (σ 1)) (x (σ 2)) (x (σ 3)) =
    quadSum (fun p q => f (p.dot q))
      (fun p q r => h (p.dot q) (p.dot r) (q.dot r) (det3 p q r ^ 2))
      (x 0) (x 1) (x 2) (x 3) := by
  apply quadSum_perm
  intro p q r s
  have hE : f (q.dot p) = f (p.dot q) := by rw [vdot_comm' p q]
  have hT (u : Vec3) :
      h (q.dot p) (q.dot u) (p.dot u) (det3 q p u ^ 2) =
        h (p.dot q) (p.dot u) (q.dot u) (det3 p q u ^ 2) := by
    rw [vdot_comm' p q, hh, det3_swap12, neg_sq]
  rw [hE, hT r, hT s]

/-- Exact `S_4` permutation invariance of `phi4`. -/
theorem phi4_perm (x : Fin 4 → Vec3) (σ : Equiv.Perm (Fin 4)) :
    phi4 (x (σ 0)) (x (σ 1)) (x (σ 2)) (x (σ 3)) = phi4 (x 0) (x 1) (x 2) (x 3) := by
  unfold phi4 h1 h2 h3 h4 h5 T1Odd T2Odd T3Odd E4Sym T4Sym E5Sym T5Sym
  rw [quadSumOdd_perm_of_symm gOdd1 (fun _ _ _ => by unfold gOdd1; ring) x σ,
      quadSumOdd_perm_of_symm gOdd2 (fun _ _ _ => by unfold gOdd2; ring) x σ,
      quadSumOdd_perm_of_symm gOdd3 (fun _ _ _ => by unfold gOdd3; ring) x σ,
      quadSumSym_perm_of_symm fSym4 hSym4 (fun _ _ _ _ => by unfold hSym4; ring) x σ,
      quadSumSym_perm_of_symm fSym5 hSym5 (fun _ _ _ _ => by unfold hSym5; ring) x σ]

/-! ### 6. Kernel-Verified Exact Checksums at Octahedral Vertices `T_1` and `T_0` -/

/-- Exact value of `phi4` at the non-degenerate octahedral 4-tuple `T_1` equals `G_oct / 12`. -/
theorem phi4_T1_eq :
    phi4 ⟨1, 0, 0⟩ ⟨-1, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ = (6 / (2 + Real.sqrt 3) ^ 3) / 12 := by
  rw [phi4, octConst_eq]
  unfold w1 w2 w3 w4 w5 h1 h2 h3 h4 h5 quadSumOdd quadSum pairTermOdd pairTerm
    T1Odd T2Odd T3Odd E4Sym T4Sym E5Sym T5Sym gOdd1 gOdd2 gOdd3 fSym4 fSym5 hSym4 hSym5
    Vec3.dot det3
  ring

/-- Exact value of `phi4` at the planar octahedral 4-tuple `T_0` equals `0`. -/
theorem phi4_T0_eq :
    phi4 ⟨1, 0, 0⟩ ⟨-1, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, -1, 0⟩ = 0 := by
  rw [phi4, octConst_eq]
  unfold w1 w2 w3 w4 w5 h1 h2 h3 h4 h5 quadSumOdd quadSum pairTermOdd pairTerm
    T1Odd T2Odd T3Odd E4Sym T4Sym E5Sym T5Sym gOdd1 gOdd2 gOdd3 fSym4 fSym5 hSym4 hSym5
    Vec3.dot det3
  ring

end Protect4
