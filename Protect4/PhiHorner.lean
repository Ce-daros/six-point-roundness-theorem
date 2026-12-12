import Protect4.SOSCert6to4
import Protect4.FiveDimChart

/-!
# Dyadic Constant Enclosures & Horner-Factored Evaluation Bridge for `phi4`

Shared verification bridge imported by both `LocalT1T0Cert.lean` (`HTaylor5`, scale `2^64`)
and `Bulk5DCert*.lean` (`TM5Kernel`/`TM5SWAR`, scale `2^50`):

1. **Exact 1-ULP Dyadic Enclosures** (`hi = lo + 1`) at BOTH scales `2^50` and `2^64` for:
   - `Real.sqrt 3`, `1 / Real.sqrt 3`, `regTetBound = 1 / (48 * Real.sqrt 3)`,
   - `octConst15 = (6 / (2 + Real.sqrt 3)^3) / 15`,
   - `w1, w2, w3, w4, w5` and `w1 / 3, w2 / 3, w3 / 3, w4 / 3, w5 / 3`,
   - `AreaPolynomial` coefficients `areaC0, areaC1, areaC2, areaC3`.
2. **Exact Horner-Factored Equivalence Lemmas**:
   - Shared-monomial Horner-in-`tij` form `phi4Horner` matching `eval_phi_deg8` term-for-term,
   - `phi4_eq_horner : phi4 a b c d = phi4Horner a b c d` (pure algebra, zero coordinate blowup).
3. **Sparse `chart5S` / `chart5N` Determinant, Dot-Product, and Face-Area Identities**:
   - Sparse formulas for `det3`, `tetDet`, dot products, and unit-sphere face squared double areas
     whenever `P 0 = ⟨0, 0, 1⟩` and `(P 2).y = 0`, specialized to `chart5S` and `chart5N`.
-/

namespace Protect4

/-! ### 1. Exact Constants & High-Precision `√3` Anchor -/

/-- Octahedral per-tetrahedron constant `(6 / (2 + √3)^3) / 15`. -/
noncomputable def octConst15 : ℝ := (6 / (2 + Real.sqrt 3) ^ 3) / 15

/-- Regular-tetrahedron score `1 / (48 √3)`. -/
noncomputable def regTetBound : ℝ := 1 / (48 * Real.sqrt 3)

/-- `AreaPolynomial` constant coefficients `c_0 .. c_3` from `Protect4/AreaPolynomial.lean`. -/
noncomputable def areaC0 : ℝ := 171 / 4 - 24 * Real.sqrt 3
noncomputable def areaC1 : ℝ := -609 / 16 + 196 / 9 * Real.sqrt 3
noncomputable def areaC2 : ℝ := 89 / 8 - 115 / 18 * Real.sqrt 3
noncomputable def areaC3 : ℝ := -17 / 16 + 11 / 18 * Real.sqrt 3

lemma octConst15_eq : octConst15 = 52 / 5 - 6 * Real.sqrt 3 := by
  rw [octConst15, octConst_eq]; ring

lemma inv_sqrt3_eq : 1 / Real.sqrt 3 = Real.sqrt 3 / 3 := by
  have h : Real.sqrt 3 ≠ 0 := by positivity
  field_simp
  rw [Real.sq_sqrt (by norm_num)]

lemma regTetBound_eq : regTetBound = Real.sqrt 3 / 144 := by
  unfold regTetBound
  have h : Real.sqrt 3 ≠ 0 := by positivity
  field_simp
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith only [hs]

/-- 40-decimal-digit enclosure of `√3`, verified in one squaring step. -/
private lemma sqrt3_tight :
    (17320508075688772935274463415058723669428 : ℝ) / 10 ^ 40 ≤ Real.sqrt 3 ∧
    Real.sqrt 3 ≤ (17320508075688772935274463415058723669429 : ℝ) / 10 ^ 40 := by
  constructor
  · exact Real.le_sqrt_of_sq_le (by norm_num)
  · exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩

private lemma bound_of_pos_sqrt3 {a b lo hi : ℝ} (hb : 0 ≤ b)
    (hlo : lo ≤ a + b * ((17320508075688772935274463415058723669428 : ℝ) / 10 ^ 40))
    (hhi : a + b * ((17320508075688772935274463415058723669429 : ℝ) / 10 ^ 40) ≤ hi) :
    lo ≤ a + b * Real.sqrt 3 ∧ a + b * Real.sqrt 3 ≤ hi := by
  obtain ⟨h1, h2⟩ := sqrt3_tight
  constructor <;> nlinarith only [hb, h1, h2, hlo, hhi]

private lemma bound_of_neg_sqrt3 {a b lo hi : ℝ} (hb : 0 ≤ b)
    (hlo : lo ≤ a - b * ((17320508075688772935274463415058723669429 : ℝ) / 10 ^ 40))
    (hhi : a - b * ((17320508075688772935274463415058723669428 : ℝ) / 10 ^ 40) ≤ hi) :
    lo ≤ a - b * Real.sqrt 3 ∧ a - b * Real.sqrt 3 ≤ hi := by
  obtain ⟨h1, h2⟩ := sqrt3_tight
  constructor <;> nlinarith only [hb, h1, h2, hlo, hhi]

/-! ### 2. Exact 1-ULP Dyadic Enclosures at Scale `2^50` (`TM5Kernel` / `TM5SWAR`) -/

theorem sqrt3_enclosure_50 :
    (1950115842888490 : ℝ) / 2 ^ 50 ≤ Real.sqrt 3 ∧
    Real.sqrt 3 ≤ (1950115842888491 : ℝ) / 2 ^ 50 := by
  obtain ⟨h1, h2⟩ := sqrt3_tight
  constructor <;> linarith only [h1, h2]

theorem inv_sqrt3_enclosure_50 :
    (650038614296163 : ℝ) / 2 ^ 50 ≤ 1 / Real.sqrt 3 ∧
    1 / Real.sqrt 3 ≤ (650038614296164 : ℝ) / 2 ^ 50 := by
  rw [inv_sqrt3_eq]
  obtain ⟨h1, h2⟩ := sqrt3_tight
  constructor <;> linarith only [h1, h2]

theorem octConst15_enclosure_50 :
    (8663973832345 : ℝ) / 2 ^ 50 ≤ octConst15 ∧
    octConst15 ≤ (8663973832346 : ℝ) / 2 ^ 50 := by
  rw [octConst15_eq]
  exact bound_of_neg_sqrt3 (by norm_num) (by norm_num) (by norm_num)

theorem w1_enclosure_50 :
    (4172626 : ℝ) / 2 ^ 50 ≤ w1 ∧ w1 ≤ (4172627 : ℝ) / 2 ^ 50 := by
  unfold w1
  exact bound_of_neg_sqrt3 (by norm_num) (by norm_num) (by norm_num)

theorem w2_enclosure_50 :
    (469500 : ℝ) / 2 ^ 50 ≤ w2 ∧ w2 ≤ (469501 : ℝ) / 2 ^ 50 := by
  unfold w2; constructor <;> norm_num

theorem w3_enclosure_50 :
    (261494 : ℝ) / 2 ^ 50 ≤ w3 ∧ w3 ≤ (261495 : ℝ) / 2 ^ 50 := by
  unfold w3
  exact bound_of_pos_sqrt3 (by norm_num) (by norm_num) (by norm_num)

theorem w4_enclosure_50 :
    (7291454 : ℝ) / 2 ^ 50 ≤ w4 ∧ w4 ≤ (7291455 : ℝ) / 2 ^ 50 := by
  unfold w4
  exact bound_of_neg_sqrt3 (by norm_num) (by norm_num) (by norm_num)

theorem w5_enclosure_50 :
    (2105432 : ℝ) / 2 ^ 50 ≤ w5 ∧ w5 ≤ (2105433 : ℝ) / 2 ^ 50 := by
  unfold w5; constructor <;> norm_num

theorem w1_div3_enclosure_50 :
    (1390875 : ℝ) / 2 ^ 50 ≤ w1 / 3 ∧ w1 / 3 ≤ (1390876 : ℝ) / 2 ^ 50 := by
  have heq : w1 / 3 = (14441604286383333 : ℝ) / 353889419250000000000 -
      (10672143 : ℝ) / 452978456640 * Real.sqrt 3 := by unfold w1; ring
  rw [heq]
  exact bound_of_neg_sqrt3 (by norm_num) (by norm_num) (by norm_num)

theorem w2_div3_enclosure_50 :
    (156500 : ℝ) / 2 ^ 50 ≤ w2 / 3 ∧ w2 / 3 ≤ (156501 : ℝ) / 2 ^ 50 := by
  unfold w2; constructor <;> norm_num

theorem w3_div3_enclosure_50 :
    (87164 : ℝ) / 2 ^ 50 ≤ w3 / 3 ∧ w3 / 3 ≤ (87165 : ℝ) / 2 ^ 50 := by
  have heq : w3 / 3 = -((2669332187876313 : ℝ) / 21651771000000000000) +
      (98633 : ℝ) / 1385713344 * Real.sqrt 3 := by unfold w3; ring
  rw [heq]
  exact bound_of_pos_sqrt3 (by norm_num) (by norm_num) (by norm_num)

theorem w4_div3_enclosure_50 :
    (2430484 : ℝ) / 2 ^ 50 ≤ w4 / 3 ∧ w4 / 3 ≤ (2430485 : ℝ) / 2 ^ 50 := by
  have heq : w4 / 3 = (48749998317 : ℝ) / 16708800000000000 -
      (9 : ℝ) / 5346816 * Real.sqrt 3 := by unfold w4; ring
  rw [heq]
  exact bound_of_neg_sqrt3 (by norm_num) (by norm_num) (by norm_num)

theorem w5_div3_enclosure_50 :
    (701810 : ℝ) / 2 ^ 50 ≤ w5 / 3 ∧ w5 / 3 ≤ (701811 : ℝ) / 2 ^ 50 := by
  unfold w5; constructor <;> norm_num

theorem regTetBound_enclosure_50 :
    (13542471131170 : ℝ) / 2 ^ 50 ≤ regTetBound ∧
    regTetBound ≤ (13542471131171 : ℝ) / 2 ^ 50 := by
  rw [regTetBound_eq]
  obtain ⟨h1, h2⟩ := sqrt3_tight
  constructor <;> linarith only [h1, h2]

theorem areaC0_enclosure_50 :
    (1329440788198401 : ℝ) / 2 ^ 50 ≤ areaC0 ∧
    areaC0 ≤ (1329440788198402 : ℝ) / 2 ^ 50 := by
  unfold areaC0
  exact bound_of_neg_sqrt3 (by norm_num) (by norm_num) (by norm_num)

theorem areaC1_enclosure_50 :
    (-385375736848025 : ℝ) / 2 ^ 50 ≤ areaC1 ∧
    areaC1 ≤ (-385375736848024 : ℝ) / 2 ^ 50 := by
  unfold areaC1
  exact bound_of_pos_sqrt3 (by norm_num) (by norm_num) (by norm_num)

theorem areaC2_enclosure_50 :
    (66563022947724 : ℝ) / 2 ^ 50 ≤ areaC2 ∧
    areaC2 ≤ (66563022947725 : ℝ) / 2 ^ 50 := by
  unfold areaC2
  exact bound_of_neg_sqrt3 (by norm_num) (by norm_num) (by norm_num)

theorem areaC3_enclosure_50 :
    (-4531191477322 : ℝ) / 2 ^ 50 ≤ areaC3 ∧
    areaC3 ≤ (-4531191477321 : ℝ) / 2 ^ 50 := by
  unfold areaC3
  exact bound_of_pos_sqrt3 (by norm_num) (by norm_num) (by norm_num)

/-! ### 3. Exact 1-ULP Dyadic Enclosures at Scale `2^64` (`HTaylor5`) -/

theorem sqrt3_enclosure_64 :
    (31950697969885030203 : ℝ) / 2 ^ 64 ≤ Real.sqrt 3 ∧
    Real.sqrt 3 ≤ (31950697969885030204 : ℝ) / 2 ^ 64 := by
  obtain ⟨h1, h2⟩ := sqrt3_tight
  constructor <;> linarith only [h1, h2]

theorem inv_sqrt3_enclosure_64 :
    (10650232656628343401 : ℝ) / 2 ^ 64 ≤ 1 / Real.sqrt 3 ∧
    1 / Real.sqrt 3 ≤ (10650232656628343402 : ℝ) / 2 ^ 64 := by
  rw [inv_sqrt3_eq]
  obtain ⟨h1, h2⟩ := sqrt3_tight
  constructor <;> linarith only [h1, h2]

theorem octConst15_enclosure_64 :
    (141950547269155587 : ℝ) / 2 ^ 64 ≤ octConst15 ∧
    octConst15 ≤ (141950547269155588 : ℝ) / 2 ^ 64 := by
  rw [octConst15_eq]
  exact bound_of_neg_sqrt3 (by norm_num) (by norm_num) (by norm_num)

theorem w1_enclosure_64 :
    (68364310767 : ℝ) / 2 ^ 64 ≤ w1 ∧ w1 ≤ (68364310768 : ℝ) / 2 ^ 64 := by
  unfold w1
  exact bound_of_neg_sqrt3 (by norm_num) (by norm_num) (by norm_num)

theorem w2_enclosure_64 :
    (7692292278 : ℝ) / 2 ^ 64 ≤ w2 ∧ w2 ≤ (7692292279 : ℝ) / 2 ^ 64 := by
  unfold w2; constructor <;> norm_num

theorem w3_enclosure_64 :
    (4284318172 : ℝ) / 2 ^ 64 ≤ w3 ∧ w3 ≤ (4284318173 : ℝ) / 2 ^ 64 := by
  unfold w3
  exact bound_of_pos_sqrt3 (by norm_num) (by norm_num) (by norm_num)

theorem w4_enclosure_64 :
    (119463183074 : ℝ) / 2 ^ 64 ≤ w4 ∧ w4 ≤ (119463183075 : ℝ) / 2 ^ 64 := by
  unfold w4
  exact bound_of_neg_sqrt3 (by norm_num) (by norm_num) (by norm_num)

theorem w5_enclosure_64 :
    (34495411417 : ℝ) / 2 ^ 64 ≤ w5 ∧ w5 ≤ (34495411418 : ℝ) / 2 ^ 64 := by
  unfold w5; constructor <;> norm_num

theorem w1_div3_enclosure_64 :
    (22788103589 : ℝ) / 2 ^ 64 ≤ w1 / 3 ∧ w1 / 3 ≤ (22788103590 : ℝ) / 2 ^ 64 := by
  have heq : w1 / 3 = (14441604286383333 : ℝ) / 353889419250000000000 -
      (10672143 : ℝ) / 452978456640 * Real.sqrt 3 := by unfold w1; ring
  rw [heq]
  exact bound_of_neg_sqrt3 (by norm_num) (by norm_num) (by norm_num)

theorem w2_div3_enclosure_64 :
    (2564097426 : ℝ) / 2 ^ 64 ≤ w2 / 3 ∧ w2 / 3 ≤ (2564097427 : ℝ) / 2 ^ 64 := by
  unfold w2; constructor <;> norm_num

theorem w3_div3_enclosure_64 :
    (1428106057 : ℝ) / 2 ^ 64 ≤ w3 / 3 ∧ w3 / 3 ≤ (1428106058 : ℝ) / 2 ^ 64 := by
  have heq : w3 / 3 = -((2669332187876313 : ℝ) / 21651771000000000000) +
      (98633 : ℝ) / 1385713344 * Real.sqrt 3 := by unfold w3; ring
  rw [heq]
  exact bound_of_pos_sqrt3 (by norm_num) (by norm_num) (by norm_num)

theorem w4_div3_enclosure_64 :
    (39821061024 : ℝ) / 2 ^ 64 ≤ w4 / 3 ∧ w4 / 3 ≤ (39821061025 : ℝ) / 2 ^ 64 := by
  have heq : w4 / 3 = (48749998317 : ℝ) / 16708800000000000 -
      (9 : ℝ) / 5346816 * Real.sqrt 3 := by unfold w4; ring
  rw [heq]
  exact bound_of_neg_sqrt3 (by norm_num) (by norm_num) (by norm_num)

theorem w5_div3_enclosure_64 :
    (11498470472 : ℝ) / 2 ^ 64 ≤ w5 / 3 ∧ w5 / 3 ≤ (11498470473 : ℝ) / 2 ^ 64 := by
  unfold w5; constructor <;> norm_num

theorem regTetBound_enclosure_64 :
    (221879847013090487 : ℝ) / 2 ^ 64 ≤ regTetBound ∧
    regTetBound ≤ (221879847013090488 : ℝ) / 2 ^ 64 := by
  rw [regTetBound_eq]
  obtain ⟨h1, h2⟩ := sqrt3_tight
  constructor <;> linarith only [h1, h2]

theorem areaC0_enclosure_64 :
    (21781557873842606708 : ℝ) / 2 ^ 64 ≤ areaC0 ∧
    areaC0 ≤ (21781557873842606709 : ℝ) / 2 ^ 64 := by
  unfold areaC0
  exact bound_of_neg_sqrt3 (by norm_num) (by norm_num) (by norm_num)

theorem areaC1_enclosure_64 :
    (-6313996072518039516 : ℝ) / 2 ^ 64 ≤ areaC1 ∧
    areaC1 ≤ (-6313996072518039515 : ℝ) / 2 ^ 64 := by
  unfold areaC1
  exact bound_of_pos_sqrt3 (by norm_num) (by norm_num) (by norm_num)

theorem areaC2_enclosure_64 :
    (1090568567975513207 : ℝ) / 2 ^ 64 ≤ areaC2 ∧
    areaC2 ≤ (1090568567975513208 : ℝ) / 2 ^ 64 := by
  unfold areaC2
  exact bound_of_neg_sqrt3 (by norm_num) (by norm_num) (by norm_num)

theorem areaC3_enclosure_64 :
    (-74239041164435691 : ℝ) / 2 ^ 64 ≤ areaC3 ∧
    areaC3 ≤ (-74239041164435690 : ℝ) / 2 ^ 64 := by
  unfold areaC3
  exact bound_of_pos_sqrt3 (by norm_num) (by norm_num) (by norm_num)

/-! ### 4. Exact Horner-Factored Evaluation Lemmas (`phi4Horner`) -/

/-- Factor-3 cleared pair contribution for `Ep_odd_d2`: `3 * pairTermOdd Tc Td`. -/
def pairOdd3 (Tc Td : ℝ) : ℝ :=
  (Tc + Td) ^ 2 * 4 - (Tc - Td) ^ 2 * 2

/-- Factor-3 cleared pair contribution for `Es_sym_d4`: `3 * pairTerm E Tc Td`. -/
def pairSym3 (E Tc Td : ℝ) : ℝ :=
  (E + (Tc + Td) * 2) ^ 2 - (Tc - Td) ^ 2 * 2

lemma pairTermOdd_eq_div3 (Tc Td : ℝ) : pairTermOdd Tc Td = pairOdd3 Tc Td / 3 := by
  unfold pairTermOdd pairOdd3; ring

lemma pairTerm_eq_div3 (E Tc Td : ℝ) : pairTerm E Tc Td = pairSym3 E Tc Td / 3 := by
  unfold pairTerm pairSym3; ring

/-- Horner-in-`tij` form of `gOdd_m` using shared `(tij, tij^2, s1 = tik+tjk, pr = tik*tjk)`. -/
def gOddHorner (v0 v1 v2 v3 v4 v5 tij tij2 s1 pr : ℝ) : ℝ :=
  (v0 + tij * v1 + tij2 * v5) + s1 * v2 + pr * v3 + tij * (s1 * v4)

/-- Horner-in-`tij` form of `fSym4` using shared `(t, t^2, t^3)`. -/
def fSym4Horner (t t2 t3 : ℝ) : ℝ :=
  -1056 + t * (-56) + t2 * 921 + t3 * (-79)

/-- Horner-in-`tij` form of `fSym5` using shared `(t, t^2, t^3)`. -/
def fSym5Horner (t t2 t3 : ℝ) : ℝ :=
  -36 + t * (-12) + t2 * (-12) + t3 * (-36)

/-- Horner-in-`tij` form of `hSym4` using shared triple invariants
`(s1, s2, s3, pr, s1pr, pr2, D2, s1D2)`. -/
def hSym4Horner (tij tij2 s1 s2 s3 pr s1pr pr2 D2 s1D2 : ℝ) : ℝ :=
  (s2 * 136 + s3 * 108 + s1pr * (-69) + D2 * 500 + pr2 * (-206) + s1D2 * 179) +
    tij * (s1 * 11 + s2 * (-30) + pr * 181 + D2 * 38 + s3 * 24) +
    tij2 * (s2 * (-133) + pr * 120)

/-- Horner-in-`tij` form of `hSym5` using shared triple invariants
`(s1, s2, s3, pr, s1pr, pr2, D2, s1D2)`. -/
def hSym5Horner (tij tij2 s1 s2 s3 pr s1pr pr2 D2 s1D2 : ℝ) : ℝ :=
  (s2 * 45 + s3 * 39 + s1pr * 27 + D2 * 12 - pr2 + s1D2 * 108) +
    tij * (s1 * (-81) + s2 * 277 + pr * 188 + D2 * (-497) + s3 * (-110)) +
    tij2 * (s2 * (-149) + pr * (-500))

lemma gOdd1_eq_horner (tij tik tjk : ℝ) :
    gOdd1 tij tik tjk =
      gOddHorner 205 168 (-270) (-500) 457 47 tij (tij ^ 2) (tik + tjk) (tik * tjk) := by
  unfold gOdd1 gOddHorner; ring

lemma gOdd2_eq_horner (tij tik tjk : ℝ) :
    gOdd2 tij tik tjk =
      gOddHorner 49 21 (-295) 500 334 88 tij (tij ^ 2) (tik + tjk) (tik * tjk) := by
  unfold gOdd2 gOddHorner; ring

lemma gOdd3_eq_horner (tij tik tjk : ℝ) :
    gOdd3 tij tik tjk =
      gOddHorner 111 500 (-167) 32 (-333) 342 tij (tij ^ 2) (tik + tjk) (tik * tjk) := by
  unfold gOdd3 gOddHorner; ring

lemma fSym4_eq_horner (t : ℝ) :
    fSym4 t = fSym4Horner t (t ^ 2) (t ^ 2 * t) := by
  unfold fSym4 fSym4Horner; ring

lemma fSym5_eq_horner (t : ℝ) :
    fSym5 t = fSym5Horner t (t ^ 2) (t ^ 2 * t) := by
  unfold fSym5 fSym5Horner; ring

lemma hSym4_eq_horner (tij tik tjk D2 : ℝ) :
    hSym4 tij tik tjk D2 =
      hSym4Horner tij (tij ^ 2)
        (tik + tjk) (tik ^ 2 + tjk ^ 2) (tik ^ 2 * tik + tjk ^ 2 * tjk)
        (tik * tjk) ((tik + tjk) * (tik * tjk)) ((tik * tjk) ^ 2)
        D2 ((tik + tjk) * D2) := by
  unfold hSym4 hSym4Horner; ring

lemma hSym5_eq_horner (tij tik tjk D2 : ℝ) :
    hSym5 tij tik tjk D2 =
      hSym5Horner tij (tij ^ 2)
        (tik + tjk) (tik ^ 2 + tjk ^ 2) (tik ^ 2 * tik + tjk ^ 2 * tjk)
        (tik * tjk) ((tik + tjk) * (tik * tjk)) ((tik * tjk) ^ 2)
        D2 ((tik + tjk) * D2) := by
  unfold hSym5 hSym5Horner; ring

/-- Per-pair shared-monomial Horner evaluator returning
`(3*h1_pair, 3*h2_pair, 3*h3_pair, 3*h4_pair, 3*h5_pair)` matching `eval_phi_deg8`
term-for-term. -/
def pairHorner5
    (tij tij2 tij3 : ℝ)
    (tac tac2 tac3 tbc tbc2 tbc3 Dc D2c : ℝ)
    (tad tad2 tad3 tbd tbd2 tbd3 Dd D2d : ℝ) :
    ℝ × ℝ × ℝ × ℝ × ℝ :=
  let s1c := tac + tbc
  let s2c := tac2 + tbc2
  let s3c := tac3 + tbc3
  let prc := tac * tbc
  let s1prc := s1c * prc
  let pr2c := prc ^ 2
  let s1D2c := s1c * D2c
  let s1d := tad + tbd
  let s2d := tad2 + tbd2
  let s3d := tad3 + tbd3
  let prd := tad * tbd
  let s1prd := s1d * prd
  let pr2d := prd ^ 2
  let s1D2d := s1d * D2d
  let p1 := pairOdd3
    (gOddHorner 205 168 (-270) (-500) 457 47 tij tij2 s1c prc * Dc)
    (gOddHorner 205 168 (-270) (-500) 457 47 tij tij2 s1d prd * Dd)
  let p2 := pairOdd3
    (gOddHorner 49 21 (-295) 500 334 88 tij tij2 s1c prc * Dc)
    (gOddHorner 49 21 (-295) 500 334 88 tij tij2 s1d prd * Dd)
  let p3 := pairOdd3
    (gOddHorner 111 500 (-167) 32 (-333) 342 tij tij2 s1c prc * Dc)
    (gOddHorner 111 500 (-167) 32 (-333) 342 tij tij2 s1d prd * Dd)
  let E4 := fSym4Horner tij tij2 tij3
  let p4 := pairSym3 E4
    (hSym4Horner tij tij2 s1c s2c s3c prc s1prc pr2c D2c s1D2c)
    (hSym4Horner tij tij2 s1d s2d s3d prd s1prd pr2d D2d s1D2d)
  let E5 := fSym5Horner tij tij2 tij3
  let p5 := pairSym3 E5
    (hSym5Horner tij tij2 s1c s2c s3c prc s1prc pr2c D2c s1D2c)
    (hSym5Horner tij tij2 s1d s2d s3d prd s1prd pr2d D2d s1D2d)
  (p1, p2, p3, p4, p5)

/-- Shared-monomial Horner-factored `phi4Horner`, computing the 6 pairwise dots, their
squares/cubes, and the 4 triple determinants `d012, d013, d023, d123` exactly once,
matching `eval_phi_deg8` in `TM5SWAR` and `HTaylor5`. -/
noncomputable def phi4Horner (a b c d : Vec3) : ℝ :=
  let g01 := a.dot b; let g02 := a.dot c; let g03 := a.dot d
  let g12 := b.dot c; let g13 := b.dot d; let g23 := c.dot d
  let g2_01 := g01 ^ 2; let g2_02 := g02 ^ 2; let g2_03 := g03 ^ 2
  let g2_12 := g12 ^ 2; let g2_13 := g13 ^ 2; let g2_23 := g23 ^ 2
  let g3_01 := g2_01 * g01; let g3_02 := g2_02 * g02; let g3_03 := g2_03 * g03
  let g3_12 := g2_12 * g12; let g3_13 := g2_13 * g13; let g3_23 := g2_23 * g23
  let d012 := det3 a b c
  let d013 := det3 a b d
  let d023 := det3 a c d
  let d123 := det3 b c d
  let d2_012 := d012 ^ 2
  let d2_013 := d013 ^ 2
  let d2_023 := d023 ^ 2
  let d2_123 := d123 ^ 2
  let q01 := pairHorner5 g01 g2_01 g3_01
    g02 g2_02 g3_02 g12 g2_12 g3_12 d012 d2_012
    g03 g2_03 g3_03 g13 g2_13 g3_13 d013 d2_013
  let q02 := pairHorner5 g02 g2_02 g3_02
    g01 g2_01 g3_01 g12 g2_12 g3_12 (-d012) d2_012
    g03 g2_03 g3_03 g23 g2_23 g3_23 d023 d2_023
  let q03 := pairHorner5 g03 g2_03 g3_03
    g01 g2_01 g3_01 g13 g2_13 g3_13 (-d013) d2_013
    g02 g2_02 g3_02 g23 g2_23 g3_23 (-d023) d2_023
  let q12 := pairHorner5 g12 g2_12 g3_12
    g01 g2_01 g3_01 g02 g2_02 g3_02 d012 d2_012
    g13 g2_13 g3_13 g23 g2_23 g3_23 d123 d2_123
  let q13 := pairHorner5 g13 g2_13 g3_13
    g01 g2_01 g3_01 g03 g2_03 g3_03 d013 d2_013
    g12 g2_12 g3_12 g23 g2_23 g3_23 (-d123) d2_123
  let q23 := pairHorner5 g23 g2_23 g3_23
    g02 g2_02 g3_02 g03 g2_03 g3_03 d023 d2_023
    g12 g2_12 g3_12 g13 g2_13 g3_13 d123 d2_123
  octConst15 -
    ((w1 / 3) * (q01.1 + q02.1 + q03.1 + q12.1 + q13.1 + q23.1) +
     (w2 / 3) * (q01.2.1 + q02.2.1 + q03.2.1 + q12.2.1 + q13.2.1 + q23.2.1) +
     (w3 / 3) * (q01.2.2.1 + q02.2.2.1 + q03.2.2.1 +
       q12.2.2.1 + q13.2.2.1 + q23.2.2.1) +
     (w4 / 3) * (q01.2.2.2.1 + q02.2.2.2.1 + q03.2.2.2.1 +
       q12.2.2.2.1 + q13.2.2.2.1 + q23.2.2.2.1) +
     (w5 / 3) * (q01.2.2.2.2 + q02.2.2.2.2 + q03.2.2.2.2 +
       q12.2.2.2.2 + q13.2.2.2.2 + q23.2.2.2.2))

private lemma vdot_symm (u v : Vec3) : v.dot u = u.dot v := by
  simp only [Vec3.dot]; ring

private lemma det3_swap23 (u v w : Vec3) : det3 u w v = -det3 u v w := by
  simp only [det3]; ring

private lemma det3_cyclic (u v w : Vec3) : det3 v w u = det3 u v w := by
  simp only [det3]; ring

/-- Exact algebraic equivalence between `phi4` and its shared-monomial Horner form `phi4Horner`. -/
theorem phi4_eq_horner (a b c d : Vec3) : phi4 a b c d = phi4Horner a b c d := by
  unfold phi4 phi4Horner octConst15 h1 h2 h3 h4 h5 quadSumOdd quadSum
    T1Odd T2Odd T3Odd E4Sym T4Sym E5Sym T5Sym pairHorner5
  simp only [vdot_symm a b, vdot_symm a c, vdot_symm a d, vdot_symm b c, vdot_symm b d,
    vdot_symm c d,
    det3_swap23 a b c, det3_swap23 a b d, det3_swap23 a c d, det3_swap23 b c d,
    det3_cyclic a b c, det3_cyclic a b d, det3_cyclic a c d, det3_cyclic b c d,
    neg_sq,
    gOdd1_eq_horner, gOdd2_eq_horner, gOdd3_eq_horner,
    fSym4_eq_horner, fSym5_eq_horner,
    hSym4_eq_horner, hSym5_eq_horner,
    pairTermOdd_eq_div3, pairTerm_eq_div3]
  ring

/-! ### 5. Sparse `chart5S` / `chart5N` Determinant, Dot-Product, and Face-Area Identities -/

/-- General sparse `det3` identities for any 4-tuple `P` with
`P 0 = ⟨0, 0, 1⟩` and `(P 2).y = 0`. -/
lemma det3_012_of_sparse {P : Fin 4 → Vec3} (h0 : P 0 = ⟨0, 0, 1⟩) (h2y : (P 2).y = 0) :
    det3 (P 0) (P 1) (P 2) = -(P 1).y * (P 2).x := by
  rw [h0]; simp only [det3, h2y]; ring

lemma det3_013_of_sparse {P : Fin 4 → Vec3} (h0 : P 0 = ⟨0, 0, 1⟩) :
    det3 (P 0) (P 1) (P 3) = (P 1).x * (P 3).y - (P 1).y * (P 3).x := by
  rw [h0]; simp only [det3]; ring

lemma det3_023_of_sparse {P : Fin 4 → Vec3} (h0 : P 0 = ⟨0, 0, 1⟩) (h2y : (P 2).y = 0) :
    det3 (P 0) (P 2) (P 3) = (P 2).x * (P 3).y := by
  rw [h0]; simp only [det3, h2y]; ring

lemma det3_123_of_sparse {P : Fin 4 → Vec3} (h2y : (P 2).y = 0) :
    det3 (P 1) (P 2) (P 3) =
      (P 2).x * ((P 1).z * (P 3).y - (P 1).y * (P 3).z) -
        (P 2).z * ((P 1).x * (P 3).y - (P 1).y * (P 3).x) := by
  simp only [det3, h2y]; ring

/-- Tetrahedron volume determinant expressed directly in terms of the 4 triple determinants. -/
lemma tetDet_eq_det3_sum (a b c d : Vec3) :
    tetDet a b c d = det3 b c d - det3 a c d + det3 a b d - det3 a b c := by
  simp only [tetDet, det3, sub_x, sub_y, sub_z]; ring

/-- Sparse dot-product formulas when `P 0 = ⟨0, 0, 1⟩` and `(P 2).y = 0`. -/
lemma dot_0_of_sparse {P : Fin 4 → Vec3} (h0 : P 0 = ⟨0, 0, 1⟩) (i : Fin 4) :
    (P 0).dot (P i) = (P i).z := by
  rw [h0]; simp only [Vec3.dot]; ring

lemma dot_12_of_sparse {P : Fin 4 → Vec3} (h2y : (P 2).y = 0) :
    (P 1).dot (P 2) = (P 1).x * (P 2).x + (P 1).z * (P 2).z := by
  simp only [Vec3.dot, h2y]; ring

lemma dot_23_of_sparse {P : Fin 4 → Vec3} (h2y : (P 2).y = 0) :
    (P 2).dot (P 3) = (P 2).x * (P 3).x + (P 2).z * (P 3).z := by
  simp only [Vec3.dot, h2y]; ring

/-- Unit-sphere triangular squared double area directly from pairwise dots and `det3^2`. -/
theorem unit_faceDoubleAreaSq_eq {a b c : Vec3}
    (ha : a.normSq = 1) (hb : b.normSq = 1) (hc : c.normSq = 1) :
    ((b - a).cross (c - a)).normSq =
      2 * (1 - a.dot b) * (1 - a.dot c) * (1 - b.dot c) + det3 a b c ^ 2 := by
  have h := unitTriangle_doubleArea_sq ha hb hc
  rw [sqDist_eq_two_sub_twice_dot ha hb, sqDist_eq_two_sub_twice_dot ha hc,
    sqDist_eq_two_sub_twice_dot hb hc] at h
  linarith only [h]

/-! #### Specializations to `chart5S` and `chart5N` -/

lemma chart5S_zero (u1 v1 t2 u3 v3 : ℝ) :
    chart5S u1 v1 t2 u3 v3 0 = ⟨0, 0, 1⟩ := rfl

lemma chart5S_two_y (u1 v1 t2 u3 v3 : ℝ) :
    (chart5S u1 v1 t2 u3 v3 2).y = 0 := rfl

lemma chart5N_zero (u1 v1 t2 u3 v3 : ℝ) :
    chart5N u1 v1 t2 u3 v3 0 = ⟨0, 0, 1⟩ := rfl

lemma chart5N_two_y (u1 v1 t2 u3 v3 : ℝ) :
    (chart5N u1 v1 t2 u3 v3 2).y = 0 := rfl

theorem chart5S_det3_012 (u1 v1 t2 u3 v3 : ℝ) :
    let P := chart5S u1 v1 t2 u3 v3
    det3 (P 0) (P 1) (P 2) = -(P 1).y * (P 2).x :=
  det3_012_of_sparse (chart5S_zero u1 v1 t2 u3 v3) (chart5S_two_y u1 v1 t2 u3 v3)

theorem chart5S_det3_013 (u1 v1 t2 u3 v3 : ℝ) :
    let P := chart5S u1 v1 t2 u3 v3
    det3 (P 0) (P 1) (P 3) = (P 1).x * (P 3).y - (P 1).y * (P 3).x :=
  det3_013_of_sparse (chart5S_zero u1 v1 t2 u3 v3)

theorem chart5S_det3_023 (u1 v1 t2 u3 v3 : ℝ) :
    let P := chart5S u1 v1 t2 u3 v3
    det3 (P 0) (P 2) (P 3) = (P 2).x * (P 3).y :=
  det3_023_of_sparse (chart5S_zero u1 v1 t2 u3 v3) (chart5S_two_y u1 v1 t2 u3 v3)

theorem chart5S_det3_123 (u1 v1 t2 u3 v3 : ℝ) :
    let P := chart5S u1 v1 t2 u3 v3
    det3 (P 1) (P 2) (P 3) =
      (P 2).x * ((P 1).z * (P 3).y - (P 1).y * (P 3).z) -
        (P 2).z * ((P 1).x * (P 3).y - (P 1).y * (P 3).x) :=
  det3_123_of_sparse (chart5S_two_y u1 v1 t2 u3 v3)

theorem chart5N_det3_012 (u1 v1 t2 u3 v3 : ℝ) :
    let P := chart5N u1 v1 t2 u3 v3
    det3 (P 0) (P 1) (P 2) = -(P 1).y * (P 2).x :=
  det3_012_of_sparse (chart5N_zero u1 v1 t2 u3 v3) (chart5N_two_y u1 v1 t2 u3 v3)

theorem chart5N_det3_013 (u1 v1 t2 u3 v3 : ℝ) :
    let P := chart5N u1 v1 t2 u3 v3
    det3 (P 0) (P 1) (P 3) = (P 1).x * (P 3).y - (P 1).y * (P 3).x :=
  det3_013_of_sparse (chart5N_zero u1 v1 t2 u3 v3)

theorem chart5N_det3_023 (u1 v1 t2 u3 v3 : ℝ) :
    let P := chart5N u1 v1 t2 u3 v3
    det3 (P 0) (P 2) (P 3) = (P 2).x * (P 3).y :=
  det3_023_of_sparse (chart5N_zero u1 v1 t2 u3 v3) (chart5N_two_y u1 v1 t2 u3 v3)

theorem chart5N_det3_123 (u1 v1 t2 u3 v3 : ℝ) :
    let P := chart5N u1 v1 t2 u3 v3
    det3 (P 1) (P 2) (P 3) =
      (P 2).x * ((P 1).z * (P 3).y - (P 1).y * (P 3).z) -
        (P 2).z * ((P 1).x * (P 3).y - (P 1).y * (P 3).x) :=
  det3_123_of_sparse (chart5N_two_y u1 v1 t2 u3 v3)

end Protect4
