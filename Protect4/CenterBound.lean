import Protect4.ProofCore

/-! The scalar inequality arising from the two area bounds for an antipodal pair. -/

namespace Protect4

private lemma reciprocal_cube_certificate (a g : ℝ) (hg : g ^ 2 = 3) :
    let z := (a ^ 2 + 2) / 6
    let b := a + g * z
    let p := a ^ 2 + 2 * g * a * z + 3
    let w := a - 2
    p ^ 3 - (2 + g) ^ 3 * b * (4 * b ^ 2 - 3 * p) =
      (12 + 7 * g) * w + ((2671 / 2 + 769 * g) * w ^ 2 +
      (1974 + 10588 / 9 * g) * w ^ 3 + (2615 / 2 + 2474 / 3 * g) * w ^ 4 +
      (501 + 697 / 2 * g) * w ^ 5 + (235 / 2 + 869 / 9 * g) * w ^ 6 +
      (16 + 53 / 3 * g) * w ^ 7 + (1 + 2 * g) * w ^ 8 + g / 9 * w ^ 9) := by
  have hg3 : g ^ 3 = 3 * g := by linear_combination g * hg
  have hg4 : g ^ 4 = 9 := by linear_combination (g ^ 2 + 3) * hg
  have hg5 : g ^ 5 = 9 * g := by linear_combination g * hg4
  have hg6 : g ^ 6 = 27 := by linear_combination g ^ 2 * hg4 + 9 * hg
  dsimp
  ring_nf
  simp only [hg6, hg5, hg4, hg3, hg]
  ring

private lemma reciprocal_cube_pair {a u v : ℝ}
    (ha : 2 ≤ a) (hu : 0 < u) (hv : 0 < v)
    (huv : u * v = 1) (hza : (u + v) / 2 = (a ^ 2 + 2) / 6) :
    let score := 1 / (a + Real.sqrt 3 * u) ^ 3 + 1 / (a + Real.sqrt 3 * v) ^ 3
    score ≤ 2 / (2 + Real.sqrt 3) ^ 3 ∧
      (score = 2 / (2 + Real.sqrt 3) ^ 3 → a = 2) := by
  let g := Real.sqrt 3
  have hg : 0 ≤ g := Real.sqrt_nonneg _
  have hg2 : g ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let x := a + g * u
  let y := a + g * v
  let z := (a ^ 2 + 2) / 6
  let b := a + g * z
  let p := a ^ 2 + 2 * g * a * z + 3
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  have hk : 0 < 2 + g := by dsimp [g]; positivity
  have hsum : x + y = 2 * b := by
    dsimp [x, y, b, z]
    linear_combination 2 * g * hza
  have hprod : x * y = p := by
    dsimp [x, y, p, z]
    linear_combination 2 * g * a * hza + g ^ 2 * huv + hg2
  have hcubes : x ^ 3 + y ^ 3 = 2 * b * (4 * b ^ 2 - 3 * p) := by
    calc
      x ^ 3 + y ^ 3 = (x + y) * ((x + y) ^ 2 - 3 * (x * y)) := by ring
      _ = 2 * b * (4 * b ^ 2 - 3 * p) := by rw [hsum, hprod]; ring
  have hcertificate :
      (12 + 7 * g) * (a - 2) ≤ p ^ 3 - (2 + g) ^ 3 * b * (4 * b ^ 2 - 3 * p) := by
    have hid := reciprocal_cube_certificate a g hg2
    change p ^ 3 - (2 + g) ^ 3 * b * (4 * b ^ 2 - 3 * p) = _ at hid
    rw [hid]
    have hw : 0 ≤ a - 2 := by linarith
    exact le_add_of_nonneg_right (by positivity)
  have hlead : 0 ≤ (12 + 7 * g) * (a - 2) := by
    have hw : 0 ≤ a - 2 := by linarith
    positivity
  change (1 / x ^ 3 + 1 / y ^ 3 ≤ 2 / (2 + g) ^ 3) ∧
    (1 / x ^ 3 + 1 / y ^ 3 = 2 / (2 + g) ^ 3 → a = 2)
  rw [show 1 / x ^ 3 + 1 / y ^ 3 = (x ^ 3 + y ^ 3) / (x * y) ^ 3 by
    field_simp [ne_of_gt hx, ne_of_gt hy]; ring]
  have hp3 : 0 < (x * y) ^ 3 := by positivity
  have hk3 : 0 < (2 + g) ^ 3 := by positivity
  constructor
  · apply (div_le_div_iff₀ hp3 hk3).2
    rw [hprod, hcubes]
    have hnonneg := hlead.trans hcertificate
    linear_combination 2 * hnonneg
  · intro heq
    have hcross := (div_eq_div_iff hp3.ne' hk3.ne').1 heq
    rw [hprod, hcubes] at hcross
    have hzero : p ^ 3 - (2 + g) ^ 3 * b * (4 * b ^ 2 - 3 * p) = 0 := by
      linear_combination -hcross / 2
    rw [hzero] at hcertificate
    have hleadpos : (0 : ℝ) < 12 + 7 * g := by positivity
    have : a - 2 ≤ 0 := nonpos_of_mul_nonpos_right hcertificate hleadpos
    linarith

private lemma scaled_sqrt_lower {c k R d t U : ℝ}
    (hc : 0 ≤ c) (hk : 0 < k) (hR : 0 < R) (ht : 0 < t)
    (hd : t ^ 12 = d) (hscale : k ^ 6 * R ^ 2 = c)
    (hU : 0 ≤ U) (hUsq : U ^ 2 = c + 2 * d / R) :
    Real.sqrt 3 * k ≤ U / t ^ 4 := by
  let A := c / t ^ 8
  let B := t ^ 4 / R
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hnon : 0 ≤ U / t ^ 4 := by positivity
  have hgsq : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hprod : A * B * B = k ^ 6 := by
    dsimp [A, B]
    rw [← hscale]
    field_simp [ht.ne', hR.ne']
  have hS : (U / t ^ 4) ^ 2 = A + B + B := by
    rw [div_pow, hUsq, ← hd]
    dsimp [A, B]
    field_simp [ht.ne', hR.ne']
    ring
  have ham := mul_le_cube_mean hA hB hB
  rw [hprod, ← hS] at ham
  have hcube : ((Real.sqrt 3 * k) ^ 2) ^ 3 ≤ ((U / t ^ 4) ^ 2) ^ 3 := by
    rw [mul_pow, hgsq]
    convert ham using 1
    ring
  have hsquare := (pow_le_pow_iff_left₀ (by positivity) (by positivity)
    (by decide : (3 : ℕ) ≠ 0)).1 hcube
  exact (pow_le_pow_iff_left₀ (by positivity) hnon (by decide)).1 hsquare

private lemma common_term_bound {P Q u v t a : ℝ}
    (hPQ : P + Q = 2)
    (hu : 0 < u) (hv : 0 < v) (huv : u * v = 1)
    (hup : u ^ 6 * P = Q) (hvq : v ^ 6 * Q = P)
    (ht : 0 < t) (htc : t ^ 12 ≤ P * Q)
    (ha : 0 ≤ a) (ha2 : a ^ 2 = 6 * ((u + v) / 2) - 2) :
    2 ≤ a ∧ a ≤ 2 / t := by
  let z := (u + v) / 2
  let H := (u ^ 3 + v ^ 3) / 2
  have hz : 1 ≤ z := by
    change 1 ≤ (u + v) / 2
    nlinarith only [huv, sq_nonneg (u - v),
      show 0 ≤ u + v from by positivity]
  have hH : H = 4 * z ^ 3 - 3 * z := by
    dsimp [H, z]
    linear_combination -(3 / 2) * (u + v) * huv
  have hHsq : H ^ 2 = (u ^ 6 + v ^ 6 + 2) / 4 := by
    dsimp [H]
    linear_combination (u ^ 2 * v ^ 2 + u * v + 1) / 2 * huv
  have hhc : (P * Q) * H ^ 2 = 1 := by
    rw [hHsq]
    linear_combination (Q * hup + P * hvq + (P + Q + 2) * hPQ) / 4
  have hTH : t ^ 6 * H ≤ 1 := by
    apply (pow_le_pow_iff_left₀ (by dsimp [H]; positivity)
      (by norm_num : (0 : ℝ) ≤ 1) (by decide : (2 : ℕ) ≠ 0)).1
    calc
      (t ^ 6 * H) ^ 2 = t ^ 12 * H ^ 2 := by ring
      _ ≤ (P * Q) * H ^ 2 := mul_le_mul_of_nonneg_right htc (sq_nonneg _)
      _ = 1 ^ 2 := by rw [hhc, one_pow]
  have ha6 : a ^ 6 / 64 ≤ H := by
    have hnon : 0 ≤ z - 1 := sub_nonneg.mpr hz
    change a ^ 2 = 6 * z - 2 at ha2
    rw [hH, show a ^ 6 = (a ^ 2) ^ 3 by ring, ha2]
    have hid : 4 * z ^ 3 - 3 * z - (6 * z - 2) ^ 3 / 64 =
        (z - 1) * (9 / 2 + 21 / 4 * (z - 1) + 5 / 8 * (z - 1) ^ 2) := by ring
    have hpos : 0 ≤ (z - 1) * (9 / 2 + 21 / 4 * (z - 1) +
        5 / 8 * (z - 1) ^ 2) := by positivity
    linarith only [hid, hpos]
  constructor
  · apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      ha (by decide : (2 : ℕ) ≠ 0)).1
    change a ^ 2 = 6 * z - 2 at ha2
    nlinarith only [ha2, hz]
  · apply (le_div_iff₀ ht).2
    apply (pow_le_pow_iff_left₀ (by positivity)
      (by norm_num : (0 : ℝ) ≤ 2) (by decide : (6 : ℕ) ≠ 0)).1
    have h := (mul_le_mul_of_nonneg_left ha6 (by positivity : 0 ≤ t ^ 6)).trans hTH
    rw [mul_pow]
    nlinarith only [h]

private lemma exists_positive_nth_root {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : n ≠ 0) :
    ∃ y : ℝ, 0 < y ∧ y ^ n = x := by
  let a : ℝ := (n : ℝ)⁻¹
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hmul : a * (n : ℝ) = 1 := inv_mul_cancel₀ hn'
  exact ⟨x ^ a, Real.rpow_pos_of_pos hx _, by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, hmul, Real.rpow_one]⟩

/-- The two denominator lower bounds suffice jointly throughout the Gram
determinant range. Equality forces the regular octahedron parameters. -/
theorem center_reciprocal_bound {d r U V : ℝ}
    (hd : 0 < d) (hdet : d ≤ 1 - r ^ 2)
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hUsq : U ^ 2 = 1 - r ^ 2 + 2 * d / (1 + r))
    (hVsq : V ^ 2 = 1 - r ^ 2 + 2 * d / (1 - r)) :
    let score := d * (1 / (2 * Real.sqrt (Real.sqrt d) + U) ^ 3 +
                     1 / (2 * Real.sqrt (Real.sqrt d) + V) ^ 3)
    score ≤ 2 / (2 + Real.sqrt 3) ^ 3 ∧
      (score = 2 / (2 + Real.sqrt 3) ^ 3 → d = 1 ∧ r = 0) := by
  let P := 1 + r
  let Q := 1 - r
  let c := 1 - r ^ 2
  have hP : 0 < P := by dsimp [P]; nlinarith only [hd, hdet, sq_nonneg (r + 1)]
  have hQ : 0 < Q := by dsimp [Q]; nlinarith only [hd, hdet, sq_nonneg (r - 1)]
  have hPQ : P + Q = 2 := by dsimp [P, Q]; ring
  have hc : c = P * Q := by dsimp [c, P, Q]; ring
  have hc0 : 0 ≤ c := hd.le.trans hdet
  obtain ⟨t, ht, htd⟩ := exists_positive_nth_root hd (by decide : (12 : ℕ) ≠ 0)
  obtain ⟨u, hu, hu6⟩ := exists_positive_nth_root
    (div_pos hQ hP) (by decide : (6 : ℕ) ≠ 0)
  let v := u⁻¹
  have hv : 0 < v := inv_pos.mpr hu
  have huv : u * v = 1 := mul_inv_cancel₀ hu.ne'
  have hup : u ^ 6 * P = Q := by rw [hu6, div_mul_cancel₀ _ hP.ne']
  have hvq : v ^ 6 * Q = P := by
    calc
      v ^ 6 * Q = v ^ 6 * (u ^ 6 * P) := by rw [hup]
      _ = (u * v) ^ 6 * P := by ring
      _ = P := by rw [huv, one_pow, one_mul]
  have hUscale : u ^ 6 * P ^ 2 = c := by
    rw [hc, pow_two, ← mul_assoc, hup, mul_comm]
  have hVscale : v ^ 6 * Q ^ 2 = c := by
    rw [hc, pow_two, ← mul_assoc, hvq]
  have huLower := scaled_sqrt_lower hc0 hu hP ht htd hUscale hU hUsq
  have hvLower := scaled_sqrt_lower hc0 hv hQ ht htd hVscale hV hVsq
  let z := (u + v) / 2
  have hz : 1 ≤ z := by
    change 1 ≤ (u + v) / 2
    nlinarith only [huv, sq_nonneg (u - v), show 0 ≤ u + v from by positivity]
  let a := Real.sqrt (6 * z - 2)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = 6 * z - 2 := Real.sq_sqrt (by linarith)
  have htc : t ^ 12 ≤ P * Q := by rw [htd, ← hc]; exact hdet
  obtain ⟨haMin, haMax⟩ := common_term_bound hPQ hu hv huv hup hvq ht htc ha0 ha2
  have hza : (u + v) / 2 = (a ^ 2 + 2) / 6 := by
    change z = (a ^ 2 + 2) / 6
    linarith only [ha2]
  let g := Real.sqrt 3
  have hg : 0 < g := by dsimp [g]; positivity
  let x := a + g * u
  let y := a + g * v
  let R := (2 * t ^ 3 + U) / t ^ 4
  let S := (2 * t ^ 3 + V) / t ^ 4
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  have hReq : R = 2 / t + U / t ^ 4 := by
    dsimp [R]
    field_simp [ht.ne']
  have hSeq : S = 2 / t + V / t ^ 4 := by
    dsimp [S]
    field_simp [ht.ne']
  have hxR : x ≤ R := by rw [hReq]; exact add_le_add haMax huLower
  have hyS : y ≤ S := by rw [hSeq]; exact add_le_add haMax hvLower
  have hRx : 1 / R ^ 3 ≤ 1 / x ^ 3 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hx.le hxR 3)
  have hSy : 1 / S ^ 3 ≤ 1 / y ^ 3 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hy.le hyS 3)
  have hroot : Real.sqrt (Real.sqrt d) = t ^ 3 := by
    rw [← htd, show t ^ 12 = (t ^ 6) ^ 2 by ring, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (show 0 ≤ t ^ 6 from by positivity),
      show t ^ 6 = (t ^ 3) ^ 2 by ring, Real.sqrt_sq_eq_abs,
      abs_of_nonneg (show 0 ≤ t ^ 3 from by positivity)]
  have hscore : d * (1 / (2 * Real.sqrt (Real.sqrt d) + U) ^ 3 +
        1 / (2 * Real.sqrt (Real.sqrt d) + V) ^ 3) = 1 / R ^ 3 + 1 / S ^ 3 := by
    rw [hroot, ← htd]
    dsimp [R, S]
    rw [div_pow, div_pow, one_div_div, one_div_div]
    ring
  obtain ⟨hbound, heq⟩ := reciprocal_cube_pair haMin hu hv huv hza
  change (1 / x ^ 3 + 1 / y ^ 3 ≤ _) at hbound
  change (1 / x ^ 3 + 1 / y ^ 3 = _ → a = 2) at heq
  dsimp only
  rw [hscore]
  constructor
  · exact (add_le_add hRx hSy).trans hbound
  · intro hscoreeq
    have hxyeq : 1 / x ^ 3 + 1 / y ^ 3 = 2 / (2 + Real.sqrt 3) ^ 3 := by
      linarith only [hbound, hRx, hSy, hscoreeq]
    have haeq : a = 2 := heq hxyeq
    have htEq : t = 1 := by
      have hInvEq : 1 / R ^ 3 = 1 / x ^ 3 := by
        linarith only [hscoreeq, hxyeq, hRx, hSy]
      have hxREq : x = R := by
        by_contra! hne
        have hlt := lt_of_le_of_ne hxR hne
        have hpow := pow_lt_pow_left₀ hlt hx.le (by decide : (3 : ℕ) ≠ 0)
        have hinv := (div_lt_div_iff_of_pos_left
          (by norm_num : (0 : ℝ) < 1) (by positivity : 0 < R ^ 3)
          (by positivity : 0 < x ^ 3)).2 hpow
        linarith only [hinv, hInvEq]
      have htermEq : a = 2 / t := by
        rw [hReq] at hxREq
        change a + Real.sqrt 3 * u = 2 / t + U / t ^ 4 at hxREq
        linarith only [hxREq, huLower, haMax]
      rw [haeq, eq_div_iff ht.ne'] at htermEq
      linarith only [htermEq]
    constructor
    · rw [← htd, htEq, one_pow]
    · rw [haeq] at ha2
      have hzEq : u + v = 2 := by
        change (2 : ℝ) ^ 2 = 6 * ((u + v) / 2) - 2 at ha2
        linarith only [ha2]
      have huvEq : u = v := by
        have hsq : (u - v) ^ 2 = 0 := by
          have hsumSq : (u + v) ^ 2 = 4 := by rw [hzEq]; norm_num
          linear_combination hsumSq - 4 * huv
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      have huEq : u = 1 := by linarith only [hzEq, huvEq]
      rw [huEq, one_pow, one_mul] at hup
      dsimp [P, Q] at hup
      linarith only [hup]

end Protect4
