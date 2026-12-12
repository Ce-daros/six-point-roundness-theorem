import Protect4.FiveDimChart
import Protect4.LocalMinorant

/-! Pure-kernel offset-binary `Nat` interval and 5-variable Taylor model (`TM2_5`, `TM3_5`)
verification engine for 5D branch-and-bound certification of `Protect4Conjecture`.

All computational arithmetic uses kernel-primitive `Nat` operations (`Nat.add`, `Nat.sub`,
`Nat.mul`, `Nat.div`, `Nat.shiftRight`, `Nat.shiftLeft`, `Nat.ble`, `Nat.beq`) at fixed-point
scale `2^80` (`1 ULP ≈ 8.3e-25`) with offset bias `2^114` and magnitude cap `2^94`.
Every interval and Taylor model carries an `ok : Bool` sentinel so all soundness theorems
are completely unconditional (`Mem` holds trivially when `ok = false`). -/

namespace Protect4.Wide

/-! ### 1. Offset-Binary `Nat` Fixed-Point Arithmetic (`SCALE = 2^80`, `BIAS = 2^114`) -/

/-- Fractional bit-shift (`80` bits, `1 ULP ≈ 8.27e-25`). -/
abbrev SHIFT : Nat := 80

/-- Fixed-point scale `2^80`. -/
abbrev SCALE : Nat := 1208925819614629174706176

/-- `SCALE - 1 = 2^80 - 1`. -/
abbrev SCALE_SUB1 : Nat := 1208925819614629174706175

/-- Signed-encoding offset bias `2^114`. -/
abbrev BIAS : Nat := 20769187434139310514121985316880384

/-- `2 * BIAS = 2^115`. -/
abbrev TWO_BIAS : Nat := 41538374868278621028243970633760768

/-- Maximum magnitude `2^94` (`|val| ≤ 2^14 = 16384`). -/
abbrev MAX_V : Nat := 19807040628566084398385987584

/-- Lower valid offset-binary code `BIAS - MAX_V`. -/
abbrev BIAS_LO : Nat := 20769167627098681948037586930892800

/-- Upper valid offset-binary code `BIAS + MAX_V`. -/
abbrev BIAS_HI : Nat := 20769207241179939080206383702867968

/-- Offset-binary encoding of `0`. -/
abbrev ZERO : Nat := 20769187434139310514121985316880384

/-- Offset-binary encoding of `1`. -/
abbrev ONE : Nat := 20769187435348236333736614491586560

/-- Offset-binary encoding of `-1`. -/
abbrev NEG_ONE : Nat := 20769187432930384694507356142174208

/-- Offset-binary encoding of `1/2`. -/
abbrev HALF : Nat := 20769187434743773423929299904233472

/-- Maximum product magnitude `(MAX_V * MAX_V) / SCALE = 2^108`. -/
abbrev PROD_CAP : Nat := 324518553658426726783156020576256

/-- `SCALE^4 = 2^320`. -/
abbrev SCALE_4 : Nat := 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936576

/-- Real value of an offset-binary `Nat` code. -/
noncomputable def toReal (a : Nat) : ℝ :=
  ((a : ℝ) - (BIAS : ℝ)) / (SCALE : ℝ)

/-- Nonnegative real magnitude `r / SCALE`. -/
noncomputable def radReal (r : Nat) : ℝ :=
  (r : ℝ) / (SCALE : ℝ)

/-- Signed magnitude `|a - BIAS|` in scaled units. -/
@[inline] def nabs (a : Nat) : Nat :=
  if BIAS.ble a then a - BIAS else BIAS - a

/-- Range check `BIAS - MAX_V ≤ a ≤ BIAS + MAX_V`. -/
@[inline] def inRange (a : Nat) : Bool :=
  BIAS_LO.ble a && a.ble BIAS_HI

/-- Offset-binary addition (exact when `BIAS ≤ a + b`). -/
@[inline] def nadd (a b : Nat) : Nat := a + b - BIAS

/-- Offset-binary subtraction (exact when `b ≤ a + BIAS`). -/
@[inline] def nsub (a b : Nat) : Nat := a + BIAS - b

/-- Offset-binary negation (exact when `a ≤ 2 * BIAS`). -/
@[inline] def nneg (a : Nat) : Nat := TWO_BIAS - a

/-- Nonnegative scaled multiplication rounded down: `⌊(x * y) / SCALE⌋`. -/
@[inline] def rmulLo (x y : Nat) : Nat := (x * y) >>> SHIFT

/-- Nonnegative scaled multiplication rounded up: `⌈(x * y) / SCALE⌉`. -/
@[inline] def rmulHi (x y : Nat) : Nat := (x * y + SCALE_SUB1) >>> SHIFT

/-- Offset-binary multiplication truncated toward zero (`≤ 1 ULP` error). -/
@[inline] def nmul (a b : Nat) : Nat :=
  let p := (nabs a * nabs b) >>> SHIFT
  if (BIAS.ble a) == (BIAS.ble b) then BIAS + p else BIAS - p

/-- Offset-binary multiplication rounded down (`toReal (nmulLo a b) ≤ toReal a * toReal b`). -/
@[inline] def nmulLo (a b : Nat) : Nat :=
  let prod := nabs a * nabs b
  if (BIAS.ble a) == (BIAS.ble b) then
    BIAS + (prod >>> SHIFT)
  else
    BIAS - ((prod + SCALE_SUB1) >>> SHIFT)

/-- Offset-binary multiplication rounded up (`toReal a * toReal b ≤ toReal (nmulHi a b)`). -/
@[inline] def nmulHi (a b : Nat) : Nat :=
  let prod := nabs a * nabs b
  if (BIAS.ble a) == (BIAS.ble b) then
    BIAS + ((prod + SCALE_SUB1) >>> SHIFT)
  else
    BIAS - (prod >>> SHIFT)

/-- Signed arithmetic right shift by `k` bits toward zero (`≤ 1 ULP` error from `/ 2^k`). -/
@[inline] def nshr (a k : Nat) : Nat :=
  let p := nabs a >>> k
  if BIAS.ble a then BIAS + p else BIAS - p

/-- Nonnegative scaled division rounded down: `⌊(x * SCALE) / y⌋`. -/
@[inline] def rdivLo (x y : Nat) : Nat := (x <<< SHIFT) / y

/-- Nonnegative scaled division rounded up: `⌈(x * SCALE) / y⌉`. -/
@[inline] def rdivHi (x y : Nat) : Nat := ((x <<< SHIFT) + (y - 1)) / y

/-- Exact scaled `1 / x^3` rounded down: `⌊SCALE^4 / x^3⌋`. -/
@[inline] def rinvCubeLo (x : Nat) : Nat := SCALE_4 / (x * x * x)

/-- Exact scaled `1 / x^3` rounded up: `⌈SCALE^4 / x^3⌉`. -/
@[inline] def rinvCubeHi (x : Nat) : Nat :=
  let d := x * x * x
  (SCALE_4 + (d - 1)) / d

/-- Bit-length helper for fast integer square-root initial guess (handles all `n < 2^256`). -/
@[inline] def bitLen128 (n : Nat) : Nat :=
  let (n, r) := if (n >>> 128).beq 0 then (n, 0) else (n >>> 128, 128)
  let (n, r) := if (n >>> 64).beq 0 then (n, r) else (n >>> 64, r + 64)
  let (n, r) := if (n >>> 32).beq 0 then (n, r) else (n >>> 32, r + 32)
  let (n, r) := if (n >>> 16).beq 0 then (n, r) else (n >>> 16, r + 16)
  let (n, r) := if (n >>> 8).beq 0 then (n, r) else (n >>> 8, r + 8)
  let (n, r) := if (n >>> 4).beq 0 then (n, r) else (n >>> 4, r + 4)
  let (n, r) := if (n >>> 2).beq 0 then (n, r) else (n >>> 2, r + 2)
  if (n >>> 1).beq 0 then r + 1 else r + 2

/-- Eight-step unrolled Heron integer square root (pure kernel `Nat.div`/`shiftRight`). -/
@[inline] def fastIsqrt (n : Nat) : Nat :=
  if n.beq 0 then 0
  else
    let g0 := 1 <<< ((bitLen128 n + 1) >>> 1)
    let g1 := (g0 + n / g0) >>> 1
    let g2 := (g1 + n / g1) >>> 1
    let g3 := (g2 + n / g2) >>> 1
    let g4 := (g3 + n / g3) >>> 1
    let g5 := (g4 + n / g4) >>> 1
    let g6 := (g5 + n / g5) >>> 1
    let g7 := (g6 + n / g6) >>> 1
    let g8 := (g7 + n / g7) >>> 1
    if (g8 * g8).ble n then g8 else g8 - 1

/-- Self-verifying integer square root: returns `(s, true)` only when `s^2 ≤ n < (s + 1)^2`. -/
@[inline] def checkedIsqrt (n : Nat) : Nat × Bool :=
  if n.beq 0 then (0, true)
  else
    let s := fastIsqrt n
    if (s * s).ble n && n.ble ((s + 1) * (s + 1) - 1) then (s, true)
    else (0, false)

/-- Verified scaled square root `[lo, hi]` enclosing `√(x / SCALE)`. -/
@[inline] def rsqrtLoHi (x : Nat) : Nat × Nat × Bool :=
  let n := x <<< SHIFT
  let (s, ok) := checkedIsqrt n
  if ok then
    let hi := if (s * s).beq n then s else s + 1
    (s, hi, true)
  else (0, 0, false)

/-- Fused 2-term multiply-add. -/
def madd2 (a1 b1 a2 b2 : Nat) : Nat :=
  nadd (nmul a1 b1) (nmul a2 b2)

/-- Fused 3-term multiply-add. -/
def madd3 (a1 b1 a2 b2 a3 b3 : Nat) : Nat :=
  nadd (madd2 a1 b1 a2 b2) (nmul a3 b3)

/-- Fused 4-term multiply-add. -/
def madd4 (a1 b1 a2 b2 a3 b3 a4 b4 : Nat) : Nat :=
  nadd (madd2 a1 b1 a2 b2) (madd2 a3 b3 a4 b4)

/-- Fused 6-term multiply-add. -/
def madd6 (a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : Nat) : Nat :=
  nadd (madd3 a1 b1 a2 b2 a3 b3) (madd3 a4 b4 a5 b5 a6 b6)

/-- Fused 8-term multiply-add. -/
def madd8 (a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 a8 b8 : Nat) : Nat :=
  nadd (madd4 a1 b1 a2 b2 a3 b3 a4 b4) (madd4 a5 b5 a6 b6 a7 b7 a8 b8)

/-! #### Soundness Lemmas for Offset-Binary `Nat` Arithmetic -/

lemma scale_pos : (0 : ℝ) < (SCALE : ℝ) := by positivity

lemma scale_ne_zero : (SCALE : ℝ) ≠ 0 := scale_pos.ne'

lemma radReal_nonneg (r : Nat) : 0 ≤ radReal r := by
  unfold radReal; positivity

lemma radReal_zero : radReal 0 = 0 := by
  simp [radReal]

lemma radReal_add (r s : Nat) : radReal (r + s) = radReal r + radReal s := by
  simp only [radReal, Nat.cast_add]; ring

lemma radReal_mono {r s : Nat} (h : r ≤ s) : radReal r ≤ radReal s := by
  unfold radReal
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) scale_pos.le

lemma toReal_mono {a b : Nat} (h : a ≤ b) : toReal a ≤ toReal b := by
  unfold toReal
  exact div_le_div_of_nonneg_right (by linarith [Nat.cast_le (α := ℝ).mpr h]) scale_pos.le

lemma toReal_lt_toReal {a b : Nat} (h : a < b) : toReal a < toReal b := by
  unfold toReal
  exact div_lt_div_of_pos_right (by linarith [Nat.cast_lt (α := ℝ).mpr h]) scale_pos

lemma toReal_zero : toReal ZERO = 0 := by
  simp [toReal, ZERO]

lemma toReal_one : toReal ONE = 1 := by
  norm_num [toReal, ONE, BIAS, SCALE]

lemma toReal_neg_one : toReal NEG_ONE = -1 := by
  norm_num [toReal, NEG_ONE, BIAS, SCALE]

lemma toReal_half : toReal HALF = 1 / 2 := by
  norm_num [toReal, HALF, BIAS, SCALE]

lemma toReal_add_rad (a r : Nat) : toReal (a + r) = toReal a + radReal r := by
  unfold toReal radReal
  push_cast
  ring

lemma toReal_sub_rad {a r : Nat} (h : r ≤ a) : toReal (a - r) = toReal a - radReal r := by
  unfold toReal radReal
  rw [Nat.cast_sub h]
  ring

lemma toReal_bias_add (x : Nat) : toReal (BIAS + x) = radReal x := by
  unfold toReal radReal
  push_cast
  ring

lemma toReal_bias_sub {x : Nat} (h : x ≤ BIAS) : toReal (BIAS - x) = -radReal x := by
  unfold toReal radReal
  rw [Nat.cast_sub h]
  ring

lemma nabs_eq_sub_of_ge {a : Nat} (h : BIAS ≤ a) : nabs a = a - BIAS := by
  simp [nabs, Nat.ble_eq.mpr h]

lemma nabs_eq_sub_of_lt {a : Nat} (h : a < BIAS) : nabs a = BIAS - a := by
  have hnb : BIAS.ble a = false := by
    cases hb : BIAS.ble a with
    | false => rfl
    | true => exact absurd (Nat.ble_eq.mp hb) (by omega)
  simp [nabs, hnb]

lemma nabs_toReal (a : Nat) : radReal (nabs a) = |toReal a| := by
  unfold radReal toReal
  by_cases h : BIAS ≤ a
  · rw [nabs_eq_sub_of_ge h, Nat.cast_sub h,
      abs_of_nonneg (div_nonneg (by linarith [Nat.cast_le (α := ℝ).mpr h]) scale_pos.le)]
  · have hlt : a < BIAS := by omega
    rw [nabs_eq_sub_of_lt hlt, Nat.cast_sub hlt.le,
      abs_of_neg (div_neg_of_neg_of_pos (by linarith [Nat.cast_lt (α := ℝ).mpr hlt]) scale_pos)]
    ring

lemma toReal_eq_sign_nabs (a : Nat) :
    (BIAS ≤ a → toReal a = radReal (nabs a)) ∧
    (a < BIAS → toReal a = -radReal (nabs a)) := by
  constructor
  · intro h
    rw [nabs_eq_sub_of_ge h, toReal, radReal, Nat.cast_sub h]
  · intro h
    rw [nabs_eq_sub_of_lt h, toReal, radReal, Nat.cast_sub h.le]
    ring

lemma inRange_iff (a : Nat) :
    inRange a = true ↔ BIAS_LO ≤ a ∧ a ≤ BIAS_HI := by
  simp [inRange, Bool.and_eq_true, Nat.ble_eq]

private lemma const_le_bias :
    MAX_V ≤ BIAS ∧ PROD_CAP ≤ BIAS ∧ 2 * PROD_CAP ≤ BIAS ∧ 3 * PROD_CAP ≤ BIAS ∧
    4 * PROD_CAP ≤ BIAS ∧ 6 * PROD_CAP ≤ BIAS ∧ 8 * PROD_CAP ≤ BIAS ∧
    BIAS_LO + MAX_V = BIAS ∧ BIAS + MAX_V = BIAS_HI ∧ TWO_BIAS = 2 * BIAS ∧
    0 < SCALE ∧ SCALE = SCALE_SUB1 + 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [MAX_V, BIAS, PROD_CAP, BIAS_LO, BIAS_HI, TWO_BIAS, SCALE, SCALE_SUB1]

private lemma le_ceil_div_mul {a b : Nat} (hb : 0 < b) :
    a ≤ ((a + (b - 1)) / b) * b := by
  have hdm := Nat.div_add_mod (a + (b - 1)) b
  have hlt := Nat.mod_lt (a + (b - 1)) hb
  rw [Nat.mul_comm] at hdm
  omega

lemma nabs_le_of_inRange {a : Nat} (h : inRange a = true) : nabs a ≤ MAX_V := by
  rcases (inRange_iff a).mp h with ⟨hlo, hhi⟩
  have ⟨_, _, _, _, _, _, _, hbl, hbh, _, _, _⟩ := const_le_bias
  unfold nabs
  split_ifs with hb
  · have := Nat.ble_eq.mp hb; omega
  · have : a < BIAS := by
      by_contra hc; exact hb (Nat.ble_eq.mpr (by omega))
    omega

lemma inRange_of_nabs_le {a : Nat} (h : nabs a ≤ MAX_V) : inRange a = true := by
  rw [inRange_iff]
  have ⟨_, _, _, _, _, _, _, hbl, hbh, _, _, _⟩ := const_le_bias
  by_cases hb : BIAS ≤ a
  · rw [nabs_eq_sub_of_ge hb] at h; omega
  · have hlt : a < BIAS := by omega
    rw [nabs_eq_sub_of_lt hlt] at h; omega

lemma inRange_zero : inRange ZERO = true := by decide +kernel
lemma inRange_one : inRange ONE = true := by decide +kernel
lemma inRange_neg_one : inRange NEG_ONE = true := by decide +kernel
lemma inRange_half : inRange HALF = true := by decide +kernel

lemma nadd_toReal {a b : Nat} (h : BIAS ≤ a + b) :
    toReal (nadd a b) = toReal a + toReal b := by
  unfold nadd toReal
  rw [Nat.cast_sub h, Nat.cast_add]
  ring

private lemma nadd_nabs_le_aux (B a b k1 k2 : Nat)
    (h1 : (if B ≤ a then a - B else B - a) ≤ k1)
    (h2 : (if B ≤ b then b - B else B - b) ≤ k2)
    (hk : k1 + k2 ≤ B) :
    B ≤ a + b ∧ (if B ≤ a + b - B then a + b - B - B else B - (a + b - B)) ≤ k1 + k2 := by
  split_ifs at h1 h2 ⊢ <;> omega

lemma nadd_nabs_le {a b k1 k2 : Nat} (h1 : nabs a ≤ k1) (h2 : nabs b ≤ k2)
    (hk : k1 + k2 ≤ BIAS) :
    BIAS ≤ a + b ∧ nabs (nadd a b) ≤ k1 + k2 := by
  have hnabs_eq (x : Nat) : nabs x = if BIAS ≤ x then x - BIAS else BIAS - x := by
    unfold nabs
    by_cases h : BIAS ≤ x
    · simp [Nat.ble_eq.mpr h, h]
    · have hnb : BIAS.ble x = false := by
        cases hc : BIAS.ble x with
        | false => rfl
        | true => exact absurd (Nat.ble_eq.mp hc) h
      simp [hnb, h]
  rw [hnabs_eq] at h1 h2 ⊢
  unfold nadd
  exact nadd_nabs_le_aux BIAS a b k1 k2 h1 h2 hk

lemma nsub_toReal {a b : Nat} (h : b ≤ a + BIAS) :
    toReal (nsub a b) = toReal a - toReal b := by
  unfold nsub toReal
  rw [Nat.cast_sub h, Nat.cast_add]
  ring

lemma nsub_valid_of_inRange {a b : Nat} (ha : inRange a = true) (hb : inRange b = true) :
    b ≤ a + BIAS := by
  rcases (inRange_iff a).mp ha with ⟨h1, _⟩
  rcases (inRange_iff b).mp hb with ⟨_, h2⟩
  have ⟨hm, _, _, _, _, _, _, hbl, hbh, _, _, _⟩ := const_le_bias
  have h2m : 2 * MAX_V ≤ BIAS := by norm_num [MAX_V, BIAS]
  omega

lemma nadd_valid_of_inRange {a b : Nat} (ha : inRange a = true) (hb : inRange b = true) :
    BIAS ≤ a + b := by
  rcases (inRange_iff a).mp ha with ⟨h1, _⟩
  rcases (inRange_iff b).mp hb with ⟨h2, _⟩
  have ⟨hm, _, _, _, _, _, _, hbl, hbh, _, _, _⟩ := const_le_bias
  have h2m : 2 * MAX_V ≤ BIAS := by norm_num [MAX_V, BIAS]
  omega

lemma nneg_toReal {a : Nat} (h : a ≤ TWO_BIAS) :
    toReal (nneg a) = -toReal a := by
  unfold nneg toReal
  rw [Nat.cast_sub h]
  have h2 : (TWO_BIAS : ℝ) = 2 * (BIAS : ℝ) := by norm_num [TWO_BIAS, BIAS]
  rw [h2]
  ring

lemma nneg_inRange {a : Nat} (ha : inRange a = true) :
    a ≤ TWO_BIAS ∧ inRange (nneg a) = true := by
  rcases (inRange_iff a).mp ha with ⟨hlo, hhi⟩
  have ⟨hm, _, _, _, _, _, _, hbl, hbh, h2b, _, _⟩ := const_le_bias
  constructor
  · omega
  · rw [inRange_iff]; unfold nneg; omega

lemma shiftRight_shift_eq_div (n : Nat) : n >>> SHIFT = n / SCALE := by
  have h : 2 ^ SHIFT = SCALE := by norm_num [SHIFT, SCALE]
  rw [Nat.shiftRight_eq_div_pow, h]

lemma shiftLeft_shift_eq_mul (n : Nat) : n <<< SHIFT = n * SCALE := by
  have h : 2 ^ SHIFT = SCALE := by norm_num [SHIFT, SCALE]
  rw [Nat.shiftLeft_eq, h]

lemma rmulLo_le (x y : Nat) : radReal (rmulLo x y) ≤ radReal x * radReal y := by
  unfold rmulLo radReal
  rw [shiftRight_shift_eq_div]
  have h : (x * y / SCALE : ℕ) * SCALE ≤ x * y := Nat.div_mul_le_self (x * y) SCALE
  have hR : ((x * y / SCALE : ℕ) : ℝ) * (SCALE : ℝ) ≤ (x : ℝ) * (y : ℝ) := by
    exact_mod_cast h
  have hs : 0 < (SCALE : ℝ) := scale_pos
  rw [div_mul_div_comm, div_le_div_iff₀ hs (by positivity)]
  nlinarith only [hR, hs]

lemma le_rmulHi (x y : Nat) : radReal x * radReal y ≤ radReal (rmulHi x y) := by
  unfold rmulHi radReal
  rw [shiftRight_shift_eq_div]
  have ⟨_, _, _, _, _, _, _, _, _, _, hs0, hs1⟩ := const_le_bias
  have h : x * y ≤ ((x * y + SCALE_SUB1) / SCALE) * SCALE := by
    have hsub : SCALE_SUB1 = SCALE - 1 := by omega
    rw [hsub]
    exact le_ceil_div_mul hs0
  have hR : (x : ℝ) * (y : ℝ) ≤ (((x * y + SCALE_SUB1) / SCALE : ℕ) : ℝ) * (SCALE : ℝ) := by
    exact_mod_cast h
  have hs : 0 < (SCALE : ℝ) := scale_pos
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hs]
  nlinarith only [hR, hs]

lemma rmul_err_le_one (x y : Nat) :
    radReal x * radReal y - radReal (rmulLo x y) ≤ radReal 1 ∧
    0 ≤ radReal x * radReal y - radReal (rmulLo x y) := by
  constructor
  · unfold rmulLo radReal
    rw [shiftRight_shift_eq_div]
    have ⟨_, _, _, _, _, _, _, _, _, _, hs0, _⟩ := const_le_bias
    have h : x * y ≤ (x * y / SCALE + 1) * SCALE := by
      have hdm := Nat.div_add_mod (x * y) SCALE
      have hlt := Nat.mod_lt (x * y) hs0
      rw [Nat.mul_comm] at hdm
      have hmul : (x * y / SCALE + 1) * SCALE = (x * y / SCALE) * SCALE + SCALE := by ring
      omega
    have hR : (x : ℝ) * (y : ℝ) ≤ (((x * y / SCALE : ℕ) : ℝ) + 1) * (SCALE : ℝ) := by
      exact_mod_cast h
    have hs : 0 < (SCALE : ℝ) := scale_pos
    rw [div_mul_div_comm]
    have h1 : (x : ℝ) * (y : ℝ) / ((SCALE : ℝ) * (SCALE : ℝ)) -
        ((x * y / SCALE : ℕ) : ℝ) / (SCALE : ℝ) =
        ((x : ℝ) * (y : ℝ) - ((x * y / SCALE : ℕ) : ℝ) * (SCALE : ℝ)) /
          ((SCALE : ℝ) * (SCALE : ℝ)) := by
      field_simp [scale_ne_zero]
    rw [h1, div_le_div_iff₀ (by positivity) hs]
    nlinarith only [hR, hs]
  · linarith only [rmulLo_le x y]

private lemma prod_div_le_prodCap {da db : Nat} (ha : da ≤ MAX_V) (hb : db ≤ MAX_V) :
    (da * db) >>> SHIFT ≤ PROD_CAP ∧ ((da * db + SCALE_SUB1) >>> SHIFT) ≤ PROD_CAP := by
  rw [shiftRight_shift_eq_div, shiftRight_shift_eq_div]
  have hmul : da * db ≤ MAX_V * MAX_V := Nat.mul_le_mul ha hb
  have h1 : MAX_V * MAX_V = PROD_CAP * SCALE := by norm_num [MAX_V, PROD_CAP, SCALE]
  have h2 : (MAX_V * MAX_V + SCALE_SUB1) / SCALE = PROD_CAP := by
    norm_num [MAX_V, SCALE_SUB1, SCALE, PROD_CAP]
  constructor
  · exact Nat.div_le_of_le_mul (by omega)
  · exact (Nat.div_le_div_right
      (by omega : da * db + SCALE_SUB1 ≤ MAX_V * MAX_V + SCALE_SUB1)).trans_eq h2

private lemma ble_bias_iff (a : Nat) :
    (BIAS.ble a = true ↔ BIAS ≤ a) ∧ (BIAS.ble a = false ↔ a < BIAS) := by
  constructor
  · simp [Nat.ble_eq]
  · constructor
    · intro hf
      by_contra h
      exact absurd (Nat.ble_eq.mpr (Nat.le_of_not_lt h)) (by rw [hf]; decide)
    · intro hlt
      cases hc : BIAS.ble a with
      | false => rfl
      | true => exact absurd (Nat.ble_eq.mp hc) (Nat.not_le_of_lt hlt)

private lemma prod_sign_eq (a b : Nat) :
    ((BIAS.ble a) == (BIAS.ble b)) = true →
      toReal a * toReal b = radReal (nabs a) * radReal (nabs b) := by
  intro hsame
  cases ha : BIAS.ble a <;> cases hb : BIAS.ble b
  · rw [(toReal_eq_sign_nabs a).2 ((ble_bias_iff a).2.mp ha),
        (toReal_eq_sign_nabs b).2 ((ble_bias_iff b).2.mp hb)]; ring
  · simp [ha, hb] at hsame
  · simp [ha, hb] at hsame
  · rw [(toReal_eq_sign_nabs a).1 ((ble_bias_iff a).1.mp ha),
        (toReal_eq_sign_nabs b).1 ((ble_bias_iff b).1.mp hb)]

private lemma prod_sign_ne (a b : Nat) :
    ((BIAS.ble a) == (BIAS.ble b)) = false →
      toReal a * toReal b = -(radReal (nabs a) * radReal (nabs b)) := by
  intro hdiff
  cases ha : BIAS.ble a <;> cases hb : BIAS.ble b
  · simp [ha, hb] at hdiff
  · rw [(toReal_eq_sign_nabs a).2 ((ble_bias_iff a).2.mp ha),
        (toReal_eq_sign_nabs b).1 ((ble_bias_iff b).1.mp hb)]; ring
  · rw [(toReal_eq_sign_nabs a).1 ((ble_bias_iff a).1.mp ha),
        (toReal_eq_sign_nabs b).2 ((ble_bias_iff b).2.mp hb)]; ring
  · simp [ha, hb] at hdiff

private lemma nabs_bias_add (p : Nat) : nabs (BIAS + p) = p := by
  rw [nabs_eq_sub_of_ge (Nat.le_add_right BIAS p)]
  exact Nat.add_sub_cancel_left BIAS p

private lemma nabs_bias_sub {p : Nat} (hp : p ≤ BIAS) : nabs (BIAS - p) = p := by
  by_cases h0 : p = 0
  · subst h0; rw [Nat.sub_zero, nabs_eq_sub_of_ge le_rfl, Nat.sub_self]
  · have hlt : BIAS - p < BIAS := Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero h0) hp)
      (Nat.pos_of_ne_zero h0)
    rw [nabs_eq_sub_of_lt hlt, Nat.sub_sub_self hp]

lemma nmul_props {a b : Nat} (ha : inRange a = true) (hb : inRange b = true) :
    nabs (nmul a b) ≤ PROD_CAP ∧ |toReal (nmul a b) - toReal a * toReal b| ≤ radReal 1 := by
  have hda := nabs_le_of_inRange ha
  have hdb := nabs_le_of_inRange hb
  have hp := (prod_div_le_prodCap hda hdb).1
  have ⟨_, hpcB, _, _, _, _, _, _, _, _, _, _⟩ := const_le_bias
  have hpB : (nabs a * nabs b) >>> SHIFT ≤ BIAS := le_trans hp hpcB
  have herr := rmul_err_le_one (nabs a) (nabs b)
  cases hs : ((BIAS.ble a) == (BIAS.ble b))
  · have heq : nmul a b = BIAS - ((nabs a * nabs b) >>> SHIFT) := by simp [nmul, hs]
    rw [heq]
    refine ⟨by rw [nabs_bias_sub hpB]; exact hp, ?_⟩
    rw [toReal_bias_sub hpB, prod_sign_ne a b hs]
    change |-radReal (rmulLo (nabs a) (nabs b)) - -(radReal (nabs a) * radReal (nabs b))| ≤
      radReal 1
    rw [abs_le]
    exact ⟨by linarith only [herr.2, radReal_nonneg 1], by linarith only [herr.1]⟩
  · have heq : nmul a b = BIAS + ((nabs a * nabs b) >>> SHIFT) := by simp [nmul, hs]
    rw [heq]
    refine ⟨by rw [nabs_bias_add]; exact hp, ?_⟩
    rw [toReal_bias_add, prod_sign_eq a b hs]
    change |radReal (rmulLo (nabs a) (nabs b)) - radReal (nabs a) * radReal (nabs b)| ≤ radReal 1
    rw [abs_le]
    exact ⟨by linarith only [herr.1], by linarith only [herr.2, radReal_nonneg 1]⟩

lemma nmulLo_le_and_le_nmulHi {a b : Nat} (ha : inRange a = true) (hb : inRange b = true) :
    toReal (nmulLo a b) ≤ toReal a * toReal b ∧
    toReal a * toReal b ≤ toReal (nmulHi a b) := by
  have hda := nabs_le_of_inRange ha
  have hdb := nabs_le_of_inRange hb
  have ⟨hp1, hp2⟩ := prod_div_le_prodCap hda hdb
  have ⟨_, hpcB, _, _, _, _, _, _, _, _, _, _⟩ := const_le_bias
  have hp1B : (nabs a * nabs b) >>> SHIFT ≤ BIAS := le_trans hp1 hpcB
  have hp2B : ((nabs a * nabs b + SCALE_SUB1) >>> SHIFT) ≤ BIAS := le_trans hp2 hpcB
  have hlo := rmulLo_le (nabs a) (nabs b)
  have hhi := le_rmulHi (nabs a) (nabs b)
  cases hs : ((BIAS.ble a) == (BIAS.ble b))
  · rw [prod_sign_ne a b hs]
    simp only [nmulLo, nmulHi, hs, Bool.false_eq_true, ↓reduceIte]
    rw [toReal_bias_sub hp2B, toReal_bias_sub hp1B]
    change -radReal (rmulHi (nabs a) (nabs b)) ≤ -(radReal (nabs a) * radReal (nabs b)) ∧
      -(radReal (nabs a) * radReal (nabs b)) ≤ -radReal (rmulLo (nabs a) (nabs b))
    exact ⟨by linarith only [hhi], by linarith only [hlo]⟩
  · rw [prod_sign_eq a b hs]
    simp only [nmulLo, nmulHi, hs, ↓reduceIte]
    rw [toReal_bias_add, toReal_bias_add]
    exact ⟨hlo, hhi⟩

lemma nshr_err {a : Nat} (k : Nat) (ha : inRange a = true) :
    inRange (nshr a k) = true ∧ |toReal (nshr a k) - toReal a / ((2 : ℝ) ^ k)| ≤ radReal 1 := by
  have hda : nabs a ≤ MAX_V := nabs_le_of_inRange ha
  have ⟨hmB, _, _, _, _, _, _, _, _, _, _, _⟩ := const_le_bias
  have hpow : 0 < (2 ^ k : Nat) := Nat.pow_pos (by decide)
  have hshr : nabs a >>> k = nabs a / 2 ^ k := Nat.shiftRight_eq_div_pow (nabs a) k
  have hple : nabs a >>> k ≤ MAX_V := by rw [hshr]; exact (Nat.div_le_self _ _).trans hda
  have hpB : nabs a >>> k ≤ BIAS := le_trans hple hmB
  have hdiv_bounds : (nabs a >>> k : ℕ) * 2 ^ k ≤ nabs a ∧
      nabs a ≤ ((nabs a >>> k : ℕ) + 1) * 2 ^ k := by
    rw [hshr]
    constructor
    · exact Nat.div_mul_le_self _ _
    · have hdm := Nat.div_add_mod (nabs a) (2 ^ k)
      have hlt := Nat.mod_lt (nabs a) hpow
      rw [Nat.mul_comm] at hdm
      have hmul : (nabs a / 2 ^ k + 1) * 2 ^ k = (nabs a / 2 ^ k) * 2 ^ k + 2 ^ k := by ring
      omega
  have hR1 : ((nabs a >>> k : ℕ) : ℝ) * ((2 : ℝ) ^ k) ≤ (nabs a : ℝ) := by
    exact_mod_cast hdiv_bounds.1
  have hR2 : (nabs a : ℝ) ≤ (((nabs a >>> k : ℕ) : ℝ) + 1) * ((2 : ℝ) ^ k) := by
    exact_mod_cast hdiv_bounds.2
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hrad_lo : radReal (nabs a >>> k) ≤ radReal (nabs a) / (2 : ℝ) ^ k := by
    unfold radReal
    rw [div_div, div_le_div_iff₀ scale_pos (by positivity)]
    nlinarith only [hR1, scale_pos]
  have hrad_hi : radReal (nabs a) / (2 : ℝ) ^ k - radReal (nabs a >>> k) ≤ radReal 1 := by
    unfold radReal
    rw [div_div]
    have heq : (nabs a : ℝ) / ((SCALE : ℝ) * (2 : ℝ) ^ k) -
        ((nabs a >>> k : ℕ) : ℝ) / (SCALE : ℝ) =
        ((nabs a : ℝ) - ((nabs a >>> k : ℕ) : ℝ) * (2 : ℝ) ^ k) /
          ((SCALE : ℝ) * (2 : ℝ) ^ k) := by
      field_simp [scale_ne_zero, h2pos.ne']
    rw [heq, div_le_div_iff₀ (by positivity) scale_pos]
    have hr2' : (nabs a : ℝ) - ((nabs a >>> k : ℕ) : ℝ) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k := by
      linarith only [hR2]
    have hmul := mul_le_mul_of_nonneg_right hr2' scale_pos.le
    have h1 : ((1 : ℕ) : ℝ) * ((SCALE : ℝ) * (2 : ℝ) ^ k) = (2 : ℝ) ^ k * (SCALE : ℝ) := by
      push_cast; ring
    linarith only [hmul, h1]
  by_cases hge : BIAS ≤ a
  · have hb : BIAS.ble a = true := (ble_bias_iff a).1.mpr hge
    have heq : nshr a k = BIAS + (nabs a >>> k) := by simp [nshr, hb]
    rw [heq]
    refine ⟨inRange_of_nabs_le (by rw [nabs_bias_add]; exact hple), ?_⟩
    rw [toReal_bias_add, (toReal_eq_sign_nabs a).1 hge, abs_le]
    exact ⟨by linarith only [hrad_hi], by linarith only [hrad_lo, radReal_nonneg 1]⟩
  · have hlt : a < BIAS := Nat.lt_of_not_ge hge
    have hb : BIAS.ble a = false := (ble_bias_iff a).2.mpr hlt
    have heq : nshr a k = BIAS - (nabs a >>> k) := by simp [nshr, hb]
    rw [heq]
    refine ⟨inRange_of_nabs_le (by rw [nabs_bias_sub hpB]; exact hple), ?_⟩
    rw [toReal_bias_sub hpB, (toReal_eq_sign_nabs a).2 hlt, neg_div, abs_le]
    exact ⟨by linarith only [hrad_lo, radReal_nonneg 1], by linarith only [hrad_hi]⟩

lemma rdivLo_le_and_le_rdivHi {x y : Nat} (hy : 0 < y) :
    radReal (rdivLo x y) ≤ radReal x / radReal y ∧
    radReal x / radReal y ≤ radReal (rdivHi x y) := by
  have hyR : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy
  have hdiv : radReal x / radReal y = (x : ℝ) / (y : ℝ) := by
    unfold radReal; field_simp [scale_ne_zero]
  rw [hdiv]
  constructor
  · unfold rdivLo radReal
    rw [shiftLeft_shift_eq_mul, div_le_div_iff₀ scale_pos hyR]
    have h : (x * SCALE / y) * y ≤ x * SCALE := Nat.div_mul_le_self _ _
    exact_mod_cast h
  · unfold rdivHi radReal
    rw [shiftLeft_shift_eq_mul, div_le_div_iff₀ hyR scale_pos]
    exact_mod_cast le_ceil_div_mul (a := x * SCALE) hy

lemma rinvCubeLo_le_and_le_rinvCubeHi {x : Nat} (hx : 0 < x) :
    radReal (rinvCubeLo x) ≤ (radReal x)⁻¹ ^ 3 ∧
    (radReal x)⁻¹ ^ 3 ≤ radReal (rinvCubeHi x) := by
  have hxR : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx
  have hd : 0 < x * x * x := by positivity
  have hdR : (0 : ℝ) < ((x * x * x : ℕ) : ℝ) := Nat.cast_pos.mpr hd
  have hsh : SCALE_4 = SCALE ^ 4 := by norm_num [SCALE_4, SCALE]
  have hinv : (radReal x)⁻¹ ^ 3 = (SCALE : ℝ) ^ 3 / ((x * x * x : ℕ) : ℝ) := by
    unfold radReal; push_cast; field_simp [scale_ne_zero, hxR.ne']
  rw [hinv]
  constructor
  · unfold rinvCubeLo radReal
    rw [hsh, div_le_div_iff₀ scale_pos hdR]
    have h : (SCALE ^ 4 / (x * x * x)) * (x * x * x) ≤ SCALE ^ 4 := Nat.div_mul_le_self _ _
    have hR : ((SCALE ^ 4 / (x * x * x) : ℕ) : ℝ) * ((x * x * x : ℕ) : ℝ) ≤ (SCALE : ℝ) ^ 4 := by
      exact_mod_cast h
    linarith only [hR]
  · unfold rinvCubeHi radReal
    rw [hsh, div_le_div_iff₀ hdR scale_pos]
    have h := le_ceil_div_mul (a := SCALE ^ 4) hd
    have hR : (SCALE : ℝ) ^ 4 ≤
        (((SCALE ^ 4 + (x * x * x - 1)) / (x * x * x) : ℕ) : ℝ) * ((x * x * x : ℕ) : ℝ) := by
      exact_mod_cast h
    linarith only [hR]

lemma rsqrtLoHi_sound {x lo hi : Nat} (h : rsqrtLoHi x = (lo, hi, true)) :
    radReal lo ≤ Real.sqrt (radReal x) ∧ Real.sqrt (radReal x) ≤ radReal hi := by
  unfold rsqrtLoHi at h
  cases hc : checkedIsqrt (x <<< SHIFT) with
  | mk s ok =>
    simp only [hc] at h
    cases ok with
    | false => simp at h
    | true =>
      simp only [↓reduceIte, Prod.mk.injEq, and_true] at h
      rcases h with ⟨rfl, rfl⟩
      have hsq : s * s ≤ x * SCALE ∧ x * SCALE < (s + 1) * (s + 1) := by
        unfold checkedIsqrt at hc
        rw [shiftLeft_shift_eq_mul] at hc
        by_cases h0 : x * SCALE = 0
        · have hb : (x * SCALE).beq 0 = true := Nat.beq_eq.mpr h0
          simp only [hb, ↓reduceIte, Prod.mk.injEq] at hc
          rcases hc with ⟨rfl, _⟩
          omega
        · have hb : (x * SCALE).beq 0 = false := by
            cases he : (x * SCALE).beq 0 with
            | false => rfl
            | true => exact absurd (Nat.beq_eq.mp he) h0
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at hc
          set r := fastIsqrt (x * SCALE)
          by_cases hchk :
              ((r * r).ble (x * SCALE) && (x * SCALE).ble ((r + 1) * (r + 1) - 1)) = true
          · simp only [hchk, ↓reduceIte, Prod.mk.injEq, and_true] at hc
            rw [← hc]
            simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
            have hpos : 0 < (r + 1) * (r + 1) := by positivity
            omega
          · simp [hchk] at hc
      have hlo : radReal s ≤ Real.sqrt (radReal x) := by
        apply (pow_le_pow_iff_left₀ (radReal_nonneg s) (Real.sqrt_nonneg _)
          (by decide : (2 : ℕ) ≠ 0)).1
        rw [Real.sq_sqrt (radReal_nonneg x)]
        unfold radReal
        rw [div_pow, div_le_div_iff₀ (by positivity) scale_pos]
        have hR : (s : ℝ) * (s : ℝ) ≤ (x : ℝ) * (SCALE : ℝ) := by exact_mod_cast hsq.1
        nlinarith only [hR, scale_pos]
      have hhi : Real.sqrt (radReal x) ≤
          radReal (if (s * s).beq (x <<< SHIFT) then s else s + 1) := by
        rw [shiftLeft_shift_eq_mul]
        split_ifs with heq
        · have hss : s * s = x * SCALE := Nat.beq_eq.mp heq
          apply (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (radReal_nonneg s)
            (by decide : (2 : ℕ) ≠ 0)).1
          rw [Real.sq_sqrt (radReal_nonneg x)]
          unfold radReal
          rw [div_pow, div_le_div_iff₀ scale_pos (by positivity)]
          have hR : (x : ℝ) * (SCALE : ℝ) = (s : ℝ) * (s : ℝ) := by exact_mod_cast hss.symm
          nlinarith only [hR, scale_pos]
        · apply (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (radReal_nonneg (s + 1))
            (by decide : (2 : ℕ) ≠ 0)).1
          rw [Real.sq_sqrt (radReal_nonneg x)]
          unfold radReal
          rw [div_pow, div_le_div_iff₀ scale_pos (by positivity)]
          have hR : (x : ℝ) * (SCALE : ℝ) ≤ ((s + 1 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) := by
            exact_mod_cast hsq.2.le
          nlinarith only [hR, scale_pos]
      exact ⟨hlo, hhi⟩

/-! #### Multi-term Fused Multiply-Add Bounds (for `TM2_5.mul` and `TM3_5.mul`) -/

lemma madd2_props {a1 b1 a2 b2 : Nat}
    (ha1 : inRange a1 = true) (hb1 : inRange b1 = true)
    (ha2 : inRange a2 = true) (hb2 : inRange b2 = true) :
    nabs (madd2 a1 b1 a2 b2) ≤ 2 * PROD_CAP ∧
    |toReal (madd2 a1 b1 a2 b2) - (toReal a1 * toReal b1 + toReal a2 * toReal b2)| ≤
      radReal 2 := by
  have ⟨hn1, he1⟩ := nmul_props ha1 hb1
  have ⟨hn2, he2⟩ := nmul_props ha2 hb2
  have ⟨_, _, h2p, _, _, _, _, _, _, _, _, _⟩ := const_le_bias
  have ⟨hsum, hn⟩ := nadd_nabs_le hn1 hn2 (by omega : PROD_CAP + PROD_CAP ≤ BIAS)
  refine ⟨by unfold madd2; omega, ?_⟩
  unfold madd2
  rw [nadd_toReal hsum]
  have htri : |(toReal (nmul a1 b1) + toReal (nmul a2 b2)) -
      (toReal a1 * toReal b1 + toReal a2 * toReal b2)| ≤
      |toReal (nmul a1 b1) - toReal a1 * toReal b1| +
      |toReal (nmul a2 b2) - toReal a2 * toReal b2| := by
    have : (toReal (nmul a1 b1) + toReal (nmul a2 b2)) -
        (toReal a1 * toReal b1 + toReal a2 * toReal b2) =
        (toReal (nmul a1 b1) - toReal a1 * toReal b1) +
        (toReal (nmul a2 b2) - toReal a2 * toReal b2) := by ring
    rw [this]; exact abs_add_le _ _
  have hr2 : radReal 1 + radReal 1 = radReal 2 := by rw [← radReal_add]
  linarith only [htri, he1, he2, hr2]

lemma madd3_props {a1 b1 a2 b2 a3 b3 : Nat}
    (ha1 : inRange a1 = true) (hb1 : inRange b1 = true)
    (ha2 : inRange a2 = true) (hb2 : inRange b2 = true)
    (ha3 : inRange a3 = true) (hb3 : inRange b3 = true) :
    nabs (madd3 a1 b1 a2 b2 a3 b3) ≤ 3 * PROD_CAP ∧
    |toReal (madd3 a1 b1 a2 b2 a3 b3) -
      (toReal a1 * toReal b1 + toReal a2 * toReal b2 + toReal a3 * toReal b3)| ≤
      radReal 3 := by
  have ⟨hn12, he12⟩ := madd2_props ha1 hb1 ha2 hb2
  have ⟨hn3, he3⟩ := nmul_props ha3 hb3
  have ⟨_, _, _, h3p, _, _, _, _, _, _, _, _⟩ := const_le_bias
  have ⟨hsum, hn⟩ := nadd_nabs_le hn12 hn3 (by omega : 2 * PROD_CAP + PROD_CAP ≤ BIAS)
  refine ⟨by unfold madd3; omega, ?_⟩
  unfold madd3
  rw [nadd_toReal hsum]
  have htri : |(toReal (madd2 a1 b1 a2 b2) + toReal (nmul a3 b3)) -
      (toReal a1 * toReal b1 + toReal a2 * toReal b2 + toReal a3 * toReal b3)| ≤
      |toReal (madd2 a1 b1 a2 b2) - (toReal a1 * toReal b1 + toReal a2 * toReal b2)| +
      |toReal (nmul a3 b3) - toReal a3 * toReal b3| := by
    have : (toReal (madd2 a1 b1 a2 b2) + toReal (nmul a3 b3)) -
        (toReal a1 * toReal b1 + toReal a2 * toReal b2 + toReal a3 * toReal b3) =
        (toReal (madd2 a1 b1 a2 b2) - (toReal a1 * toReal b1 + toReal a2 * toReal b2)) +
        (toReal (nmul a3 b3) - toReal a3 * toReal b3) := by ring
    rw [this]; exact abs_add_le _ _
  have hr3 : radReal 2 + radReal 1 = radReal 3 := by rw [← radReal_add]
  linarith only [htri, he12, he3, hr3]

lemma madd4_props {a1 b1 a2 b2 a3 b3 a4 b4 : Nat}
    (ha1 : inRange a1 = true) (hb1 : inRange b1 = true)
    (ha2 : inRange a2 = true) (hb2 : inRange b2 = true)
    (ha3 : inRange a3 = true) (hb3 : inRange b3 = true)
    (ha4 : inRange a4 = true) (hb4 : inRange b4 = true) :
    nabs (madd4 a1 b1 a2 b2 a3 b3 a4 b4) ≤ 4 * PROD_CAP ∧
    |toReal (madd4 a1 b1 a2 b2 a3 b3 a4 b4) -
      (toReal a1 * toReal b1 + toReal a2 * toReal b2 +
       toReal a3 * toReal b3 + toReal a4 * toReal b4)| ≤
      radReal 4 := by
  have ⟨hn12, he12⟩ := madd2_props ha1 hb1 ha2 hb2
  have ⟨hn34, he34⟩ := madd2_props ha3 hb3 ha4 hb4
  have ⟨_, _, _, _, h4p, _, _, _, _, _, _, _⟩ := const_le_bias
  have ⟨hsum, hn⟩ := nadd_nabs_le hn12 hn34 (by omega : 2 * PROD_CAP + 2 * PROD_CAP ≤ BIAS)
  refine ⟨by unfold madd4; omega, ?_⟩
  unfold madd4
  rw [nadd_toReal hsum]
  have htri : |(toReal (madd2 a1 b1 a2 b2) + toReal (madd2 a3 b3 a4 b4)) -
      (toReal a1 * toReal b1 + toReal a2 * toReal b2 +
       toReal a3 * toReal b3 + toReal a4 * toReal b4)| ≤
      |toReal (madd2 a1 b1 a2 b2) - (toReal a1 * toReal b1 + toReal a2 * toReal b2)| +
      |toReal (madd2 a3 b3 a4 b4) - (toReal a3 * toReal b3 + toReal a4 * toReal b4)| := by
    have : (toReal (madd2 a1 b1 a2 b2) + toReal (madd2 a3 b3 a4 b4)) -
        (toReal a1 * toReal b1 + toReal a2 * toReal b2 +
         toReal a3 * toReal b3 + toReal a4 * toReal b4) =
        (toReal (madd2 a1 b1 a2 b2) - (toReal a1 * toReal b1 + toReal a2 * toReal b2)) +
        (toReal (madd2 a3 b3 a4 b4) - (toReal a3 * toReal b3 + toReal a4 * toReal b4)) := by ring
    rw [this]; exact abs_add_le _ _
  have hr4 : radReal 2 + radReal 2 = radReal 4 := by rw [← radReal_add]
  linarith only [htri, he12, he34, hr4]

lemma madd6_props {a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : Nat}
    (ha1 : inRange a1 = true) (hb1 : inRange b1 = true)
    (ha2 : inRange a2 = true) (hb2 : inRange b2 = true)
    (ha3 : inRange a3 = true) (hb3 : inRange b3 = true)
    (ha4 : inRange a4 = true) (hb4 : inRange b4 = true)
    (ha5 : inRange a5 = true) (hb5 : inRange b5 = true)
    (ha6 : inRange a6 = true) (hb6 : inRange b6 = true) :
    nabs (madd6 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6) ≤ 6 * PROD_CAP ∧
    |toReal (madd6 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6) -
      (toReal a1 * toReal b1 + toReal a2 * toReal b2 + toReal a3 * toReal b3 +
       toReal a4 * toReal b4 + toReal a5 * toReal b5 + toReal a6 * toReal b6)| ≤
      radReal 6 := by
  have ⟨hn1, he1⟩ := madd3_props ha1 hb1 ha2 hb2 ha3 hb3
  have ⟨hn2, he2⟩ := madd3_props ha4 hb4 ha5 hb5 ha6 hb6
  have ⟨_, _, _, _, _, h6p, _, _, _, _, _, _⟩ := const_le_bias
  have ⟨hsum, hn⟩ := nadd_nabs_le hn1 hn2 (by omega : 3 * PROD_CAP + 3 * PROD_CAP ≤ BIAS)
  refine ⟨by unfold madd6; omega, ?_⟩
  unfold madd6
  rw [nadd_toReal hsum]
  have htri : |(toReal (madd3 a1 b1 a2 b2 a3 b3) + toReal (madd3 a4 b4 a5 b5 a6 b6)) -
      (toReal a1 * toReal b1 + toReal a2 * toReal b2 + toReal a3 * toReal b3 +
       toReal a4 * toReal b4 + toReal a5 * toReal b5 + toReal a6 * toReal b6)| ≤
      |toReal (madd3 a1 b1 a2 b2 a3 b3) -
        (toReal a1 * toReal b1 + toReal a2 * toReal b2 + toReal a3 * toReal b3)| +
      |toReal (madd3 a4 b4 a5 b5 a6 b6) -
        (toReal a4 * toReal b4 + toReal a5 * toReal b5 + toReal a6 * toReal b6)| := by
    have : (toReal (madd3 a1 b1 a2 b2 a3 b3) + toReal (madd3 a4 b4 a5 b5 a6 b6)) -
        (toReal a1 * toReal b1 + toReal a2 * toReal b2 + toReal a3 * toReal b3 +
         toReal a4 * toReal b4 + toReal a5 * toReal b5 + toReal a6 * toReal b6) =
        (toReal (madd3 a1 b1 a2 b2 a3 b3) -
          (toReal a1 * toReal b1 + toReal a2 * toReal b2 + toReal a3 * toReal b3)) +
        (toReal (madd3 a4 b4 a5 b5 a6 b6) -
          (toReal a4 * toReal b4 + toReal a5 * toReal b5 + toReal a6 * toReal b6)) := by ring
    rw [this]; exact abs_add_le _ _
  have hr6 : radReal 3 + radReal 3 = radReal 6 := by rw [← radReal_add]
  linarith only [htri, he1, he2, hr6]

lemma madd8_props {a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 a8 b8 : Nat}
    (ha1 : inRange a1 = true) (hb1 : inRange b1 = true)
    (ha2 : inRange a2 = true) (hb2 : inRange b2 = true)
    (ha3 : inRange a3 = true) (hb3 : inRange b3 = true)
    (ha4 : inRange a4 = true) (hb4 : inRange b4 = true)
    (ha5 : inRange a5 = true) (hb5 : inRange b5 = true)
    (ha6 : inRange a6 = true) (hb6 : inRange b6 = true)
    (ha7 : inRange a7 = true) (hb7 : inRange b7 = true)
    (ha8 : inRange a8 = true) (hb8 : inRange b8 = true) :
    nabs (madd8 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 a8 b8) ≤ 8 * PROD_CAP ∧
    |toReal (madd8 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 a8 b8) -
      (toReal a1 * toReal b1 + toReal a2 * toReal b2 + toReal a3 * toReal b3 +
       toReal a4 * toReal b4 + toReal a5 * toReal b5 + toReal a6 * toReal b6 +
       toReal a7 * toReal b7 + toReal a8 * toReal b8)| ≤
      radReal 8 := by
  have ⟨hn1, he1⟩ := madd4_props ha1 hb1 ha2 hb2 ha3 hb3 ha4 hb4
  have ⟨hn2, he2⟩ := madd4_props ha5 hb5 ha6 hb6 ha7 hb7 ha8 hb8
  have ⟨_, _, _, _, _, _, h8p, _, _, _, _, _⟩ := const_le_bias
  have ⟨hsum, hn⟩ := nadd_nabs_le hn1 hn2 (by omega : 4 * PROD_CAP + 4 * PROD_CAP ≤ BIAS)
  refine ⟨by unfold madd8; omega, ?_⟩
  unfold madd8
  rw [nadd_toReal hsum]
  have htri : |(toReal (madd4 a1 b1 a2 b2 a3 b3 a4 b4) + toReal (madd4 a5 b5 a6 b6 a7 b7 a8 b8)) -
      (toReal a1 * toReal b1 + toReal a2 * toReal b2 + toReal a3 * toReal b3 +
       toReal a4 * toReal b4 + toReal a5 * toReal b5 + toReal a6 * toReal b6 +
       toReal a7 * toReal b7 + toReal a8 * toReal b8)| ≤
      |toReal (madd4 a1 b1 a2 b2 a3 b3 a4 b4) -
        (toReal a1 * toReal b1 + toReal a2 * toReal b2 +
         toReal a3 * toReal b3 + toReal a4 * toReal b4)| +
      |toReal (madd4 a5 b5 a6 b6 a7 b7 a8 b8) -
        (toReal a5 * toReal b5 + toReal a6 * toReal b6 +
         toReal a7 * toReal b7 + toReal a8 * toReal b8)| := by
    have : (toReal (madd4 a1 b1 a2 b2 a3 b3 a4 b4) + toReal (madd4 a5 b5 a6 b6 a7 b7 a8 b8)) -
        (toReal a1 * toReal b1 + toReal a2 * toReal b2 + toReal a3 * toReal b3 +
         toReal a4 * toReal b4 + toReal a5 * toReal b5 + toReal a6 * toReal b6 +
         toReal a7 * toReal b7 + toReal a8 * toReal b8) =
        (toReal (madd4 a1 b1 a2 b2 a3 b3 a4 b4) -
          (toReal a1 * toReal b1 + toReal a2 * toReal b2 +
           toReal a3 * toReal b3 + toReal a4 * toReal b4)) +
        (toReal (madd4 a5 b5 a6 b6 a7 b7 a8 b8) -
          (toReal a5 * toReal b5 + toReal a6 * toReal b6 +
           toReal a7 * toReal b7 + toReal a8 * toReal b8)) := by ring
    rw [this]; exact abs_add_le _ _
  have hr8 : radReal 4 + radReal 4 = radReal 8 := by rw [← radReal_add]
  linarith only [htri, he1, he2, hr8]

/-! ### 2. Verified Offset-Binary Interval `MIv` -/

/-- Verified offset-binary interval `[lo, hi]` with unconditional validity flag `ok`. -/
structure MIv where
  lo : Nat
  hi : Nat
  ok : Bool
  deriving Repr, DecidableEq

/-- Interval membership invariant (vacuously true when `ok = false`). -/
def MIv.Mem (I : MIv) (x : ℝ) : Prop :=
  I.ok = true → inRange I.lo = true ∧ inRange I.hi = true ∧ toReal I.lo ≤ x ∧ x ≤ toReal I.hi

/-- Unbounded sentinel interval `[-∞, +∞]`. -/
@[inline] def MIv.top : MIv := ⟨ZERO, ZERO, false⟩

/-- Construct a checked interval from offset-binary bounds. -/
@[inline] def MIv.mkChecked (lo hi : Nat) (ok : Bool := true) : MIv :=
  ⟨lo, hi, ok && inRange lo && inRange hi && lo.ble hi⟩

/-- Point interval `[a, a]`. -/
@[inline] def MIv.const (a : Nat) : MIv :=
  MIv.mkChecked a a true

/-- Interval enclosure of a real number with verified midpoint `m` and radius `r`. -/
@[inline] def MIv.ofCenterRad (m r : Nat) (ok : Bool := true) : MIv :=
  if ok && r.ble m then
    MIv.mkChecked (m - r) (m + r) true
  else MIv.top

/-- Strictly positive check `0 < toReal I.lo`. -/
@[inline] def MIv.isPos (I : MIv) : Bool := I.ok && (BIAS + 1).ble I.lo

/-- Strictly negative check `toReal I.hi < 0`. -/
@[inline] def MIv.isNeg (I : MIv) : Bool := I.ok && I.hi.ble (BIAS - 1)

/-- Nonnegative check `0 ≤ toReal I.lo`. -/
@[inline] def MIv.isNonneg (I : MIv) : Bool := I.ok && BIAS.ble I.lo

/-- Interval negation. -/
@[inline] def MIv.neg (I : MIv) : MIv :=
  if I.ok then MIv.mkChecked (nneg I.hi) (nneg I.lo) true else MIv.top

/-- Interval addition. -/
@[inline] def MIv.add (I J : MIv) : MIv :=
  if I.ok && J.ok then MIv.mkChecked (nadd I.lo J.lo) (nadd I.hi J.hi) true else MIv.top

/-- Interval subtraction. -/
@[inline] def MIv.sub (I J : MIv) : MIv :=
  if I.ok && J.ok then MIv.mkChecked (nsub I.lo J.hi) (nsub I.hi J.lo) true else MIv.top

/-- Hull (join) of two intervals. -/
@[inline] def MIv.join (I J : MIv) : MIv :=
  if I.ok && J.ok then MIv.mkChecked (min I.lo J.lo) (max I.hi J.hi) true else MIv.top

/-- Interval multiplication (all four corner products with directed rounding). -/
@[inline] def MIv.mul (I J : MIv) : MIv :=
  if I.ok && J.ok then
    let l1 := nmulLo I.lo J.lo
    let l2 := nmulLo I.lo J.hi
    let l3 := nmulLo I.hi J.lo
    let l4 := nmulLo I.hi J.hi
    let h1 := nmulHi I.lo J.lo
    let h2 := nmulHi I.lo J.hi
    let h3 := nmulHi I.hi J.lo
    let h4 := nmulHi I.hi J.hi
    MIv.mkChecked (min (min l1 l2) (min l3 l4)) (max (max h1 h2) (max h3 h4)) true
  else MIv.top

/-- Tight interval squaring (`0 ≤ x^2` when `0 ∈ I`). -/
@[inline] def MIv.sq (I : MIv) : MIv :=
  if I.ok then
    if BIAS.ble I.lo then
      MIv.mkChecked (nmulLo I.lo I.lo) (nmulHi I.hi I.hi) true
    else if I.hi.ble BIAS then
      MIv.mkChecked (nmulLo I.hi I.hi) (nmulHi I.lo I.lo) true
    else
      MIv.mkChecked ZERO (max (nmulHi I.lo I.lo) (nmulHi I.hi I.hi)) true
  else MIv.top

/-- Exact monotone reciprocal `I⁻¹` on strictly positive intervals `0 < I.lo`. -/
@[inline] def MIv.inv (I : MIv) : MIv :=
  if I.ok && (BIAS + 1).ble I.lo then
    let a := I.lo - BIAS
    let b := I.hi - BIAS
    if a.beq 0 || b.beq 0 then MIv.top
    else MIv.mkChecked (BIAS + rdivLo SCALE b) (BIAS + rdivHi SCALE a) true
  else MIv.top

/-- Exact monotone inverse cube `(I⁻¹)^3` on strictly positive intervals `0 < I.lo`. -/
@[inline] def MIv.invCube (I : MIv) : MIv :=
  if I.ok && (BIAS + 1).ble I.lo then
    let a := I.lo - BIAS
    let b := I.hi - BIAS
    if a.beq 0 || b.beq 0 then MIv.top
    else MIv.mkChecked (BIAS + rinvCubeLo b) (BIAS + rinvCubeHi a) true
  else MIv.top

/-- Exact monotone square root `√I` (clamps lower endpoint to `0` when `x ≥ 0`). -/
@[inline] def MIv.sqrtAux (r1 r2 : Nat × Nat × Bool) : MIv :=
  if r1.2.2 && r2.2.2 then MIv.mkChecked (BIAS + r1.1) (BIAS + r2.2.1) true else MIv.top

@[inline] def MIv.sqrt (I : MIv) : MIv :=
  if I.ok && BIAS.ble I.hi then
    let a := if BIAS.ble I.lo then I.lo - BIAS else 0
    MIv.sqrtAux (rsqrtLoHi a) (rsqrtLoHi (I.hi - BIAS))
  else MIv.top

/-- Signed midpoint `(lo + hi) / 2` and ceiling half-width `⌈(hi - lo) / 2⌉`. -/
@[inline] def MIv.midRad (I : MIv) : Nat × Nat :=
  let m := (I.lo + I.hi) >>> 1
  let r := (I.hi - I.lo + 1) >>> 1
  (m, r)

/-! #### Soundness Theorems for `MIv` -/

lemma MIv.top_sound (x : ℝ) : MIv.top.Mem x := by
  intro h; simp [MIv.top] at h

lemma MIv.const_sound (a : Nat) : (MIv.const a).Mem (toReal a) := by
  intro h
  simp only [MIv.const, MIv.mkChecked, Bool.true_and, Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, le_rfl, le_rfl⟩

lemma MIv.isPos_sound {I : MIv} {x : ℝ} (hM : I.Mem x) (hp : I.isPos = true) : 0 < x := by
  simp only [MIv.isPos, Bool.and_eq_true, Nat.ble_eq] at hp
  rcases hM hp.1 with ⟨_, _, hlo, _⟩
  have h0 : toReal ZERO < toReal I.lo := toReal_lt_toReal (by change BIAS < I.lo; omega)
  rw [toReal_zero] at h0
  linarith only [h0, hlo]

lemma MIv.isNeg_sound {I : MIv} {x : ℝ} (hM : I.Mem x) (hn : I.isNeg = true) : x < 0 := by
  simp only [MIv.isNeg, Bool.and_eq_true, Nat.ble_eq] at hn
  rcases hM hn.1 with ⟨_, _, _, hhi⟩
  have hB : 0 < BIAS := by norm_num [BIAS]
  have h0 : toReal I.hi < toReal ZERO := toReal_lt_toReal (by change I.hi < BIAS; omega)
  rw [toReal_zero] at h0
  linarith only [h0, hhi]

lemma MIv.isNonneg_sound {I : MIv} {x : ℝ} (hM : I.Mem x) (hn : I.isNonneg = true) : 0 ≤ x := by
  simp only [MIv.isNonneg, Bool.and_eq_true, Nat.ble_eq] at hn
  rcases hM hn.1 with ⟨_, _, hlo, _⟩
  have h0 : toReal ZERO ≤ toReal I.lo := toReal_mono (by change BIAS ≤ I.lo; omega)
  rw [toReal_zero] at h0
  linarith only [h0, hlo]

lemma MIv.neg_sound {I : MIv} {x : ℝ} (hI : I.Mem x) : I.neg.Mem (-x) := by
  intro hok
  unfold MIv.neg at hok ⊢
  split_ifs at hok ⊢ with h1
  · rcases hI h1 with ⟨hlo_r, hhi_r, hlo, hhi⟩
    simp only [MIv.mkChecked, Bool.true_and, Bool.and_eq_true] at hok ⊢
    refine ⟨hok.1.1, hok.1.2, ?_, ?_⟩
    · rw [nneg_toReal (nneg_inRange hhi_r).1]; linarith only [hhi]
    · rw [nneg_toReal (nneg_inRange hlo_r).1]; linarith only [hlo]
  · simp [MIv.top] at hok

lemma MIv.add_sound {I J : MIv} {x y : ℝ} (hI : I.Mem x) (hJ : J.Mem y) :
    (I.add J).Mem (x + y) := by
  intro hok
  unfold MIv.add at hok ⊢
  split_ifs at hok ⊢ with h1
  · simp only [Bool.and_eq_true] at h1
    rcases hI h1.1 with ⟨hIlo_r, hIhi_r, hIlo, hIhi⟩
    rcases hJ h1.2 with ⟨hJlo_r, hJhi_r, hJlo, hJhi⟩
    simp only [MIv.mkChecked, Bool.true_and, Bool.and_eq_true] at hok ⊢
    refine ⟨hok.1.1, hok.1.2, ?_, ?_⟩
    · rw [nadd_toReal (nadd_valid_of_inRange hIlo_r hJlo_r)]; linarith only [hIlo, hJlo]
    · rw [nadd_toReal (nadd_valid_of_inRange hIhi_r hJhi_r)]; linarith only [hIhi, hJhi]
  · simp [MIv.top] at hok

lemma MIv.sub_sound {I J : MIv} {x y : ℝ} (hI : I.Mem x) (hJ : J.Mem y) :
    (I.sub J).Mem (x - y) := by
  intro hok
  unfold MIv.sub at hok ⊢
  split_ifs at hok ⊢ with h1
  · simp only [Bool.and_eq_true] at h1
    rcases hI h1.1 with ⟨hIlo_r, hIhi_r, hIlo, hIhi⟩
    rcases hJ h1.2 with ⟨hJlo_r, hJhi_r, hJlo, hJhi⟩
    simp only [MIv.mkChecked, Bool.true_and, Bool.and_eq_true] at hok ⊢
    refine ⟨hok.1.1, hok.1.2, ?_, ?_⟩
    · rw [nsub_toReal (nsub_valid_of_inRange hIlo_r hJhi_r)]; linarith only [hIlo, hJhi]
    · rw [nsub_toReal (nsub_valid_of_inRange hIhi_r hJlo_r)]; linarith only [hIhi, hJlo]
  · simp [MIv.top] at hok

lemma MIv.join_sound_left {I J : MIv} {x : ℝ} (hI : I.Mem x) : (I.join J).Mem x := by
  intro hok
  unfold MIv.join at hok ⊢
  split_ifs at hok ⊢ with h1
  · simp only [Bool.and_eq_true] at h1
    rcases hI h1.1 with ⟨_, _, hIlo, hIhi⟩
    simp only [MIv.mkChecked, Bool.true_and, Bool.and_eq_true] at hok ⊢
    refine ⟨hok.1.1, hok.1.2, ?_, ?_⟩
    · exact (toReal_mono (Nat.min_le_left _ _)).trans hIlo
    · exact hIhi.trans (toReal_mono (Nat.le_max_left _ _))
  · simp [MIv.top] at hok

lemma MIv.join_sound_right {I J : MIv} {x : ℝ} (hJ : J.Mem x) : (I.join J).Mem x := by
  intro hok
  unfold MIv.join at hok ⊢
  split_ifs at hok ⊢ with h1
  · simp only [Bool.and_eq_true] at h1
    rcases hJ h1.2 with ⟨_, _, hJlo, hJhi⟩
    simp only [MIv.mkChecked, Bool.true_and, Bool.and_eq_true] at hok ⊢
    refine ⟨hok.1.1, hok.1.2, ?_, ?_⟩
    · exact (toReal_mono (Nat.min_le_right _ _)).trans hJlo
    · exact hJhi.trans (toReal_mono (Nat.le_max_right _ _))
  · simp [MIv.top] at hok

lemma MIv.join_sound_between {I J : MIv} {a b x : ℝ}
    (hI : I.Mem a) (hJ : J.Mem b) (hax : a ≤ x) (hxb : x ≤ b) :
    (I.join J).Mem x := by
  intro hok
  rcases MIv.join_sound_left hI hok with ⟨hr1, hr2, hlo, _⟩
  rcases MIv.join_sound_right hJ hok with ⟨_, _, _, hhi⟩
  exact ⟨hr1, hr2, hlo.trans hax, hxb.trans hhi⟩

private lemma mul_between_corners {a b c d x y : ℝ}
    (hax : a ≤ x) (hxb : x ≤ b) (hcy : c ≤ y) (hyd : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have hx0 : 0 ≤ x - a := by linarith only [hax]
  have hx1 : 0 ≤ b - x := by linarith only [hxb]
  have hy0 : 0 ≤ y - c := by linarith only [hcy]
  have hy1 : 0 ≤ d - y := by linarith only [hyd]
  have hlin1 (t : ℝ) : min (a * t) (b * t) ≤ x * t ∧ x * t ≤ max (a * t) (b * t) := by
    by_cases ht : 0 ≤ t
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hax ht),
             (mul_le_mul_of_nonneg_right hxb ht).trans (le_max_right _ _)⟩
    · have ht' : t ≤ 0 := le_of_not_ge ht
      exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hxb ht'),
             (mul_le_mul_of_nonpos_right hax ht').trans (le_max_left _ _)⟩
  have hlin2 (u : ℝ) : min (u * c) (u * d) ≤ u * y ∧ u * y ≤ max (u * c) (u * d) := by
    by_cases hu : 0 ≤ u
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hcy hu),
             (mul_le_mul_of_nonneg_left hyd hu).trans (le_max_right _ _)⟩
    · have hu' : u ≤ 0 := le_of_not_ge hu
      exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hyd hu'),
             (mul_le_mul_of_nonpos_left hcy hu').trans (le_max_left _ _)⟩
  constructor
  · have h1 := (hlin1 y).1
    exact le_trans (min_le_min (hlin2 a).1 (hlin2 b).1) h1
  · have h2 := (hlin1 y).2
    exact le_trans h2 (max_le_max (hlin2 a).2 (hlin2 b).2)

lemma MIv.mul_sound {I J : MIv} {x y : ℝ} (hI : I.Mem x) (hJ : J.Mem y) :
    (I.mul J).Mem (x * y) := by
  intro hok
  unfold MIv.mul at hok ⊢
  split_ifs at hok ⊢ with h1
  · simp only [Bool.and_eq_true] at h1
    rcases hI h1.1 with ⟨hIlo_r, hIhi_r, hIlo, hIhi⟩
    rcases hJ h1.2 with ⟨hJlo_r, hJhi_r, hJlo, hJhi⟩
    simp only [MIv.mkChecked, Bool.true_and, Bool.and_eq_true] at hok ⊢
    have ⟨hl1, hh1⟩ := nmulLo_le_and_le_nmulHi hIlo_r hJlo_r
    have ⟨hl2, hh2⟩ := nmulLo_le_and_le_nmulHi hIlo_r hJhi_r
    have ⟨hl3, hh3⟩ := nmulLo_le_and_le_nmulHi hIhi_r hJlo_r
    have ⟨hl4, hh4⟩ := nmulLo_le_and_le_nmulHi hIhi_r hJhi_r
    have ⟨hblo, hbhi⟩ := mul_between_corners hIlo hIhi hJlo hJhi
    refine ⟨hok.1.1, hok.1.2, ?_, ?_⟩
    · have hmlo : toReal (min (min (nmulLo I.lo J.lo) (nmulLo I.lo J.hi))
          (min (nmulLo I.hi J.lo) (nmulLo I.hi J.hi))) ≤
          min (min (toReal I.lo * toReal J.lo) (toReal I.lo * toReal J.hi))
            (min (toReal I.hi * toReal J.lo) (toReal I.hi * toReal J.hi)) := by
        apply le_min
        · apply le_min
          · exact (toReal_mono ((Nat.min_le_left _ _).trans (Nat.min_le_left _ _))).trans hl1
          · exact (toReal_mono ((Nat.min_le_left _ _).trans (Nat.min_le_right _ _))).trans hl2
        · apply le_min
          · exact (toReal_mono ((Nat.min_le_right _ _).trans (Nat.min_le_left _ _))).trans hl3
          · exact (toReal_mono ((Nat.min_le_right _ _).trans (Nat.min_le_right _ _))).trans hl4
      exact hmlo.trans hblo
    · have hmhi : max (max (toReal I.lo * toReal J.lo) (toReal I.lo * toReal J.hi))
          (max (toReal I.hi * toReal J.lo) (toReal I.hi * toReal J.hi)) ≤
          toReal (max (max (nmulHi I.lo J.lo) (nmulHi I.lo J.hi))
            (max (nmulHi I.hi J.lo) (nmulHi I.hi J.hi))) := by
        apply max_le
        · apply max_le
          · exact hh1.trans (toReal_mono ((Nat.le_max_left _ _).trans (Nat.le_max_left _ _)))
          · exact hh2.trans (toReal_mono ((Nat.le_max_right _ _).trans (Nat.le_max_left _ _)))
        · apply max_le
          · exact hh3.trans (toReal_mono ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _)))
          · exact hh4.trans (toReal_mono ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)))
      exact hbhi.trans hmhi
  · simp [MIv.top] at hok

lemma MIv.sq_sound {I : MIv} {x : ℝ} (hI : I.Mem x) : I.sq.Mem (x ^ 2) := by
  intro hok
  unfold MIv.sq at hok ⊢
  split_ifs at hok ⊢ with h1 h2 h3
  · rcases hI h1 with ⟨hIlo_r, hIhi_r, hIlo, hIhi⟩
    simp only [MIv.mkChecked, Bool.true_and, Bool.and_eq_true] at hok ⊢
    have h0 : 0 ≤ toReal I.lo := by
      rw [← toReal_zero]; exact toReal_mono (Nat.ble_eq.mp h2)
    have ⟨hl, _⟩ := nmulLo_le_and_le_nmulHi hIlo_r hIlo_r
    have ⟨_, hh⟩ := nmulLo_le_and_le_nmulHi hIhi_r hIhi_r
    refine ⟨hok.1.1, hok.1.2, ?_, ?_⟩
    · nlinarith only [hl, hIlo, h0]
    · nlinarith only [hh, hIlo, hIhi, h0]
  · rcases hI h1 with ⟨hIlo_r, hIhi_r, hIlo, hIhi⟩
    simp only [MIv.mkChecked, Bool.true_and, Bool.and_eq_true] at hok ⊢
    have h0 : toReal I.hi ≤ 0 := by
      rw [← toReal_zero]; exact toReal_mono (Nat.ble_eq.mp h3)
    have ⟨hl, _⟩ := nmulLo_le_and_le_nmulHi hIhi_r hIhi_r
    have ⟨_, hh⟩ := nmulLo_le_and_le_nmulHi hIlo_r hIlo_r
    refine ⟨hok.1.1, hok.1.2, ?_, ?_⟩
    · nlinarith only [hl, hIhi, h0]
    · nlinarith only [hh, hIlo, hIhi, h0]
  · rcases hI h1 with ⟨hIlo_r, hIhi_r, hIlo, hIhi⟩
    simp only [MIv.mkChecked, Bool.true_and, Bool.and_eq_true] at hok ⊢
    have ⟨_, hh1⟩ := nmulLo_le_and_le_nmulHi hIlo_r hIlo_r
    have ⟨_, hh2⟩ := nmulLo_le_and_le_nmulHi hIhi_r hIhi_r
    refine ⟨hok.1.1, hok.1.2, ?_, ?_⟩
    · rw [toReal_zero]; exact sq_nonneg x
    · have hmax : x ^ 2 ≤ max (toReal I.lo * toReal I.lo) (toReal I.hi * toReal I.hi) := by
        by_cases hx : 0 ≤ x
        · exact (by nlinarith only [hx, hIhi] : x ^ 2 ≤ toReal I.hi * toReal I.hi).trans
            (le_max_right _ _)
        · exact (by nlinarith only [hx, hIlo] : x ^ 2 ≤ toReal I.lo * toReal I.lo).trans
            (le_max_left _ _)
      have htop : max (toReal I.lo * toReal I.lo) (toReal I.hi * toReal I.hi) ≤
          toReal (max (nmulHi I.lo I.lo) (nmulHi I.hi I.hi)) :=
        max_le (hh1.trans (toReal_mono (Nat.le_max_left _ _)))
          (hh2.trans (toReal_mono (Nat.le_max_right _ _)))
      exact hmax.trans htop
  · simp [MIv.top] at hok

lemma MIv.inv_sound {I : MIv} {x : ℝ} (hI : I.Mem x) : I.inv.Mem (x⁻¹) := by
  intro hok
  unfold MIv.inv at hok ⊢
  by_cases h1 : (I.ok && (BIAS + 1).ble I.lo) = true
  · simp only [h1, ↓reduceIte] at hok ⊢
    by_cases h2 : (((I.lo - BIAS).beq 0) || ((I.hi - BIAS).beq 0)) = true
    · simp [h2, MIv.top] at hok
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      simp only [Bool.and_eq_true, Nat.ble_eq] at h1
      rcases hI h1.1 with ⟨_, _, hIlo, hIhi⟩
      simp only [MIv.mkChecked, Bool.true_and, Bool.and_eq_true] at hok ⊢
      have ha_pos : 0 < I.lo - BIAS := by omega
      have hb_pos : 0 < I.hi - BIAS := by
        simp only [Bool.or_eq_true, Nat.beq_eq, not_or] at h2
        exact Nat.pos_of_ne_zero h2.2
      have ha_eq : toReal I.lo = radReal (I.lo - BIAS) := by
        rw [toReal, radReal, Nat.cast_sub (by omega)]
      have hb_eq : toReal I.hi = radReal (I.hi - BIAS) := by
        have hge : BIAS ≤ I.hi := by
          have : toReal I.lo ≤ toReal I.hi := hIlo.trans hIhi
          unfold toReal at this
          have hlt : (I.lo : ℝ) ≤ (I.hi : ℝ) := by
            have := (div_le_div_iff_of_pos_right scale_pos).mp this; linarith
          have : I.lo ≤ I.hi := by exact_mod_cast hlt
          omega
        rw [toReal, radReal, Nat.cast_sub hge]
      have haR : 0 < toReal I.lo := by rw [ha_eq]; unfold radReal; positivity
      have hxR : 0 < x := lt_of_lt_of_le haR hIlo
      have hradS : radReal SCALE = 1 := by unfold radReal; field_simp [scale_ne_zero]
      have hdiv_b := (rdivLo_le_and_le_rdivHi (x := SCALE) hb_pos).1
      have hdiv_a := (rdivLo_le_and_le_rdivHi (x := SCALE) ha_pos).2
      rw [hradS, one_div, ← hb_eq] at hdiv_b
      rw [hradS, one_div, ← ha_eq] at hdiv_a
      refine ⟨hok.1.1, hok.1.2, ?_, ?_⟩
      · rw [toReal_bias_add]
        exact hdiv_b.trans (inv_anti₀ hxR hIhi)
      · rw [toReal_bias_add]
        exact (inv_anti₀ haR hIlo).trans hdiv_a
  · simp [h1, MIv.top] at hok

lemma MIv.invCube_sound {I : MIv} {x : ℝ} (hI : I.Mem x) : I.invCube.Mem (x⁻¹ ^ 3) := by
  intro hok
  unfold MIv.invCube at hok ⊢
  by_cases h1 : (I.ok && (BIAS + 1).ble I.lo) = true
  · simp only [h1, ↓reduceIte] at hok ⊢
    by_cases h2 : (((I.lo - BIAS).beq 0) || ((I.hi - BIAS).beq 0)) = true
    · simp [h2, MIv.top] at hok
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      simp only [Bool.and_eq_true, Nat.ble_eq] at h1
      rcases hI h1.1 with ⟨_, _, hIlo, hIhi⟩
      simp only [MIv.mkChecked, Bool.true_and, Bool.and_eq_true] at hok ⊢
      have ha_pos : 0 < I.lo - BIAS := by omega
      have hb_pos : 0 < I.hi - BIAS := by
        simp only [Bool.or_eq_true, Nat.beq_eq, not_or] at h2
        exact Nat.pos_of_ne_zero h2.2
      have ha_eq : toReal I.lo = radReal (I.lo - BIAS) := by
        rw [toReal, radReal, Nat.cast_sub (by omega)]
      have hb_eq : toReal I.hi = radReal (I.hi - BIAS) := by
        have hge : BIAS ≤ I.hi := by
          have : toReal I.lo ≤ toReal I.hi := hIlo.trans hIhi
          unfold toReal at this
          have hlt : (I.lo : ℝ) ≤ (I.hi : ℝ) := by
            have := (div_le_div_iff_of_pos_right scale_pos).mp this; linarith
          have : I.lo ≤ I.hi := by exact_mod_cast hlt
          omega
        rw [toReal, radReal, Nat.cast_sub hge]
      have haR : 0 < toReal I.lo := by rw [ha_eq]; unfold radReal; positivity
      have hxR : 0 < x := lt_of_lt_of_le haR hIlo
      have hcb_b := (rinvCubeLo_le_and_le_rinvCubeHi hb_pos).1
      have hcb_a := (rinvCubeLo_le_and_le_rinvCubeHi ha_pos).2
      rw [← hb_eq] at hcb_b
      rw [← ha_eq] at hcb_a
      have hbR : 0 < toReal I.hi := lt_of_lt_of_le hxR hIhi
      refine ⟨hok.1.1, hok.1.2, ?_, ?_⟩
      · rw [toReal_bias_add]
        exact hcb_b.trans (pow_le_pow_left₀ (inv_nonneg.mpr hbR.le) (inv_anti₀ hxR hIhi) 3)
      · rw [toReal_bias_add]
        exact (pow_le_pow_left₀ (inv_nonneg.mpr hxR.le) (inv_anti₀ haR hIlo) 3).trans hcb_a
  · simp [h1, MIv.top] at hok

private lemma MIv.sqrtAux_sound {a b : Nat} {x : ℝ}
    (ha : radReal a ≤ x) (hb : x ≤ radReal b) :
    (MIv.sqrtAux (rsqrtLoHi a) (rsqrtLoHi b)).Mem (Real.sqrt x) := by
  intro hok
  unfold MIv.sqrtAux at hok ⊢
  cases hsq1 : rsqrtLoHi a with
  | mk alo r1 =>
    cases r1 with
    | mk ahi ok1 =>
      cases hsq2 : rsqrtLoHi b with
      | mk blo r2 =>
        cases r2 with
        | mk bhi ok2 =>
          rw [hsq1, hsq2] at hok
          dsimp only at hok ⊢
          by_cases hoks : (ok1 && ok2) = true
          · simp only [hoks, ↓reduceIte] at hok ⊢
            simp only [Bool.and_eq_true] at hoks
            rcases hoks with ⟨rfl, rfl⟩
            have h1s := (rsqrtLoHi_sound hsq1).1
            have h2s := (rsqrtLoHi_sound hsq2).2
            simp only [MIv.mkChecked, Bool.true_and, Bool.and_eq_true] at hok ⊢
            refine ⟨hok.1.1, hok.1.2, ?_, ?_⟩
            · rw [toReal_bias_add]
              exact h1s.trans (Real.sqrt_le_sqrt ha)
            · rw [toReal_bias_add]
              exact (Real.sqrt_le_sqrt hb).trans h2s
          · simp [hoks, MIv.top] at hok

lemma MIv.sqrt_sound {I : MIv} {x : ℝ} (hI : I.Mem x) (hx : 0 ≤ x) :
    I.sqrt.Mem (Real.sqrt x) := by
  intro hok
  unfold MIv.sqrt at hok ⊢
  by_cases h1 : (I.ok && BIAS.ble I.hi) = true
  · simp only [h1, ↓reduceIte] at hok ⊢
    simp only [Bool.and_eq_true, Nat.ble_eq] at h1
    rcases hI h1.1 with ⟨_, _, hIlo, hIhi⟩
    have ha_le : radReal (if BIAS.ble I.lo then I.lo - BIAS else 0) ≤ x := by
      split_ifs with hge
      · have hge' : BIAS ≤ I.lo := Nat.ble_eq.mp hge
        have heq : radReal (I.lo - BIAS) = toReal I.lo := by
          rw [toReal, radReal, Nat.cast_sub hge']
        rw [heq]; exact hIlo
      · rw [radReal_zero]; exact hx
    have hb_ge : x ≤ radReal (I.hi - BIAS) := by
      have heq : radReal (I.hi - BIAS) = toReal I.hi := by
        rw [toReal, radReal, Nat.cast_sub h1.2]
      rw [heq]; exact hIhi
    exact MIv.sqrtAux_sound ha_le hb_ge hok
  · simp [h1, MIv.top] at hok

lemma MIv.midRad_sound {I : MIv} {x : ℝ} (hI : I.Mem x) (hok : I.ok = true) :
    inRange (I.midRad.1) = true ∧ |x - toReal (I.midRad.1)| ≤ radReal (I.midRad.2) := by
  rcases hI hok with ⟨hlo_r, hhi_r, hlo, hhi⟩
  rcases (inRange_iff I.lo).mp hlo_r with ⟨h1, h2⟩
  rcases (inRange_iff I.hi).mp hhi_r with ⟨h3, h4⟩
  have hle : I.lo ≤ I.hi := by
    have : toReal I.lo ≤ toReal I.hi := hlo.trans hhi
    unfold toReal at this
    have hR : (I.lo : ℝ) ≤ (I.hi : ℝ) := by
      have := (div_le_div_iff_of_pos_right scale_pos).mp this; linarith
    exact_mod_cast hR
  dsimp [MIv.midRad]
  have hm_eq : (I.lo + I.hi) >>> 1 = (I.lo + I.hi) / 2 := Nat.shiftRight_eq_div_pow _ 1
  have hr_eq : (I.hi - I.lo + 1) >>> 1 = (I.hi - I.lo + 1) / 2 := Nat.shiftRight_eq_div_pow _ 1
  rw [hm_eq, hr_eq]
  refine ⟨(inRange_iff _).mpr ⟨by omega, by omega⟩, ?_⟩
  have hbl_pos : 1 ≤ BIAS_LO := by norm_num [BIAS_LO]
  have hlo_m : (I.lo + I.hi) / 2 - (I.hi - I.lo + 1) / 2 ≤ I.lo := by omega
  have hhi_m : I.hi ≤ (I.lo + I.hi) / 2 + (I.hi - I.lo + 1) / 2 := by omega
  have hr_le_m : (I.hi - I.lo + 1) / 2 ≤ (I.lo + I.hi) / 2 := by omega
  have hl1 : toReal ((I.lo + I.hi) / 2) - radReal ((I.hi - I.lo + 1) / 2) ≤ toReal I.lo := by
    rw [← toReal_sub_rad hr_le_m]; exact toReal_mono hlo_m
  have hh1 : toReal I.hi ≤ toReal ((I.lo + I.hi) / 2) + radReal ((I.hi - I.lo + 1) / 2) := by
    rw [← toReal_add_rad]; exact toReal_mono hhi_m
  rw [abs_le]
  exact ⟨by linarith only [hlo, hl1], by linarith only [hhi, hh1]⟩

/-! ### 3. Five-Variable Degree-2 Taylor Model `TM2_5` (21 Flat `Nat` Coefficients) -/

/-- Helper: `2 * nmul a b` using a single `nmul` (for dedicated squaring). -/
@[inline] def smul2 (a b : Nat) : Nat :=
  let p := nmul a b
  nadd p p

lemma smul2_props {a b : Nat} (ha : inRange a = true) (hb : inRange b = true) :
    nabs (smul2 a b) ≤ 2 * PROD_CAP ∧
    |toReal (smul2 a b) - 2 * (toReal a * toReal b)| ≤ radReal 2 := by
  have ⟨hn, he⟩ := nmul_props ha hb
  have ⟨_, _, h2p, _, _, _, _, _, _, _, _, _⟩ := const_le_bias
  have ⟨hsum, hna⟩ := nadd_nabs_le hn hn (by omega : PROD_CAP + PROD_CAP ≤ BIAS)
  refine ⟨by unfold smul2; omega, ?_⟩
  unfold smul2
  rw [nadd_toReal hsum]
  have h1 : toReal (nmul a b) + toReal (nmul a b) - 2 * (toReal a * toReal b) =
      2 * (toReal (nmul a b) - toReal a * toReal b) := by ring
  rw [h1, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hr2 : 2 * radReal 1 = radReal 2 := by unfold radReal; push_cast; ring
  linarith only [he, hr2]

lemma sq_diag_props {a0 aii ai : Nat}
    (h0 : inRange a0 = true) (hii : inRange aii = true) (hi : inRange ai = true) :
    |toReal (nadd (smul2 a0 aii) (nmul ai ai)) -
      (2 * (toReal a0 * toReal aii) + toReal ai * toReal ai)| ≤ radReal 3 := by
  have ⟨hn1, he1⟩ := smul2_props h0 hii
  have ⟨hn2, he2⟩ := nmul_props hi hi
  have ⟨_, _, _, h3p, _, _, _, _, _, _, _, _⟩ := const_le_bias
  have ⟨hsum, _⟩ := nadd_nabs_le hn1 hn2 (by omega : 2 * PROD_CAP + PROD_CAP ≤ BIAS)
  rw [nadd_toReal hsum]
  have htri : |(toReal (smul2 a0 aii) + toReal (nmul ai ai)) -
      (2 * (toReal a0 * toReal aii) + toReal ai * toReal ai)| ≤
      |toReal (smul2 a0 aii) - 2 * (toReal a0 * toReal aii)| +
      |toReal (nmul ai ai) - toReal ai * toReal ai| := by
    have : (toReal (smul2 a0 aii) + toReal (nmul ai ai)) -
        (2 * (toReal a0 * toReal aii) + toReal ai * toReal ai) =
        (toReal (smul2 a0 aii) - 2 * (toReal a0 * toReal aii)) +
        (toReal (nmul ai ai) - toReal ai * toReal ai) := by ring
    rw [this]; exact abs_add_le _ _
  have hr3 : radReal 2 + radReal 1 = radReal 3 := by rw [← radReal_add]
  linarith only [htri, he1, he2, hr3]

lemma sq_off_props {a0 aij ai aj : Nat}
    (h0 : inRange a0 = true) (hij : inRange aij = true)
    (hi : inRange ai = true) (hj : inRange aj = true) :
    |toReal (nadd (smul2 a0 aij) (smul2 ai aj)) -
      (2 * (toReal a0 * toReal aij) + 2 * (toReal ai * toReal aj))| ≤ radReal 4 := by
  have ⟨hn1, he1⟩ := smul2_props h0 hij
  have ⟨hn2, he2⟩ := smul2_props hi hj
  have ⟨_, _, _, _, h4p, _, _, _, _, _, _, _⟩ := const_le_bias
  have ⟨hsum, _⟩ := nadd_nabs_le hn1 hn2 (by omega : 2 * PROD_CAP + 2 * PROD_CAP ≤ BIAS)
  rw [nadd_toReal hsum]
  have htri : |(toReal (smul2 a0 aij) + toReal (smul2 ai aj)) -
      (2 * (toReal a0 * toReal aij) + 2 * (toReal ai * toReal aj))| ≤
      |toReal (smul2 a0 aij) - 2 * (toReal a0 * toReal aij)| +
      |toReal (smul2 ai aj) - 2 * (toReal ai * toReal aj)| := by
    have : (toReal (smul2 a0 aij) + toReal (smul2 ai aj)) -
        (2 * (toReal a0 * toReal aij) + 2 * (toReal ai * toReal aj)) =
        (toReal (smul2 a0 aij) - 2 * (toReal a0 * toReal aij)) +
        (toReal (smul2 ai aj) - 2 * (toReal ai * toReal aj)) := by ring
    rw [this]; exact abs_add_le _ _
  have hr4 : radReal 2 + radReal 2 = radReal 4 := by rw [← radReal_add]
  linarith only [htri, he1, he2, hr4]

private lemma abs_mul_le_of_le_one {c x : ℝ} (hx : |x| ≤ 1) : |c * x| ≤ |c| := by
  rw [abs_mul]
  calc
    |c| * |x| ≤ |c| * 1 := mul_le_mul_of_nonneg_left hx (abs_nonneg c)
    _ = |c| := mul_one |c|

private lemma abs_mul2_le_of_le_one {c x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |c * (x * y)| ≤ |c| := by
  rw [abs_mul, abs_mul]
  have hxy : |x| * |y| ≤ 1 := by
    calc |x| * |y| ≤ 1 * 1 := mul_le_mul hx hy (abs_nonneg y) zero_le_one
    _ = 1 := one_mul 1
  calc
    |c| * (|x| * |y|) ≤ |c| * 1 := mul_le_mul_of_nonneg_left hxy (abs_nonneg c)
    _ = |c| := mul_one |c|

private lemma abs_mul3_le_of_le_one {c x y w : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hw : |w| ≤ 1) :
    |c * (x * y * w)| ≤ |c| := by
  rw [abs_mul, abs_mul, abs_mul]
  have hxyw : |x| * |y| * |w| ≤ 1 := by
    have hxy : |x| * |y| ≤ 1 := by
      calc |x| * |y| ≤ 1 * 1 := mul_le_mul hx hy (abs_nonneg y) zero_le_one
      _ = 1 := one_mul 1
    calc |x| * |y| * |w| ≤ 1 * 1 := mul_le_mul hxy hw (abs_nonneg w) zero_le_one
    _ = 1 := one_mul 1
  calc
    |c| * (|x| * |y| * |w|) ≤ |c| * 1 := mul_le_mul_of_nonneg_left hxyw (abs_nonneg c)
    _ = |c| := mul_one |c|

/-- Positive-part and negative-part scaled magnitudes for sharp diagonal `z_i^2 ∈ [0, 1]` bounds. -/
@[inline] def nposPart (a : Nat) : Nat := if BIAS.ble a then a - BIAS else 0
@[inline] def nnegPart (a : Nat) : Nat := if BIAS.ble a then 0 else BIAS - a

private lemma diag_sq_bounds (a : Nat) {x : ℝ} (hx : |x| ≤ 1) :
    -radReal (nnegPart a) ≤ toReal a * (x * x) ∧
    toReal a * (x * x) ≤ radReal (nposPart a) := by
  have hxx0 : 0 ≤ x * x := mul_self_nonneg x
  have hxx1 : x * x ≤ 1 := by
    have h1 : |x * x| ≤ 1 := by
      rw [abs_mul]
      calc |x| * |x| ≤ 1 * 1 := mul_le_mul hx hx (abs_nonneg x) zero_le_one
      _ = 1 := one_mul 1
    exact (abs_le.mp h1).2
  by_cases hge : BIAS ≤ a
  · have hb : BIAS.ble a = true := (ble_bias_iff a).1.mpr hge
    simp only [nposPart, nnegPart, hb, ↓reduceIte, radReal_zero, neg_zero]
    have ha0 : 0 ≤ toReal a := by
      rw [(toReal_eq_sign_nabs a).1 hge]; exact radReal_nonneg _
    have ha_eq : toReal a = radReal (a - BIAS) := by
      rw [(toReal_eq_sign_nabs a).1 hge, nabs_eq_sub_of_ge hge]
    rw [ha_eq] at ha0 ⊢
    exact ⟨mul_nonneg ha0 hxx0, by nlinarith only [ha0, hxx1]⟩
  · have hlt : a < BIAS := Nat.lt_of_not_ge hge
    have hb : BIAS.ble a = false := (ble_bias_iff a).2.mpr hlt
    simp only [nposPart, nnegPart, hb, Bool.false_eq_true, ↓reduceIte, radReal_zero]
    have ha_eq : toReal a = -radReal (BIAS - a) := by
      rw [(toReal_eq_sign_nabs a).2 hlt, nabs_eq_sub_of_lt hlt]
    have hr0 : 0 ≤ radReal (BIAS - a) := radReal_nonneg _
    rw [ha_eq]
    exact ⟨by nlinarith only [hr0, hxx1], by nlinarith only [hr0, hxx0]⟩

/-- Flat 21-coefficient degree-2 Taylor model in 5 variables on `[-1, 1]^5`. -/
structure TM2_5 where
  c0 : Nat
  c1_0 : Nat
  c1_1 : Nat
  c1_2 : Nat
  c1_3 : Nat
  c1_4 : Nat
  c2_00 : Nat
  c2_01 : Nat
  c2_02 : Nat
  c2_03 : Nat
  c2_04 : Nat
  c2_11 : Nat
  c2_12 : Nat
  c2_13 : Nat
  c2_14 : Nat
  c2_22 : Nat
  c2_23 : Nat
  c2_24 : Nat
  c2_33 : Nat
  c2_34 : Nat
  c2_44 : Nat
  rad : Nat
  ok : Bool
  deriving Repr, DecidableEq

/-- Range validity check for all 21 polynomial coefficients of `TM2_5`. -/
@[inline] def TM2_5.allInRange (t : TM2_5) : Bool :=
  inRange t.c0 &&
  inRange t.c1_0 && inRange t.c1_1 && inRange t.c1_2 && inRange t.c1_3 && inRange t.c1_4 &&
  inRange t.c2_00 && inRange t.c2_01 && inRange t.c2_02 && inRange t.c2_03 && inRange t.c2_04 &&
  inRange t.c2_11 && inRange t.c2_12 && inRange t.c2_13 && inRange t.c2_14 &&
  inRange t.c2_22 && inRange t.c2_23 && inRange t.c2_24 &&
  inRange t.c2_33 && inRange t.c2_34 && inRange t.c2_44

/-- Degree-0 part of `TM2_5`. -/
noncomputable def TM2_5.eval0 (t : TM2_5) : ℝ := toReal t.c0

/-- Degree-1 homogeneous part of `TM2_5`. -/
noncomputable def TM2_5.eval1 (t : TM2_5) (z : Fin 5 → ℝ) : ℝ :=
  toReal t.c1_0 * z 0 + toReal t.c1_1 * z 1 + toReal t.c1_2 * z 2 +
  toReal t.c1_3 * z 3 + toReal t.c1_4 * z 4

/-- Degree-2 homogeneous part of `TM2_5`. -/
noncomputable def TM2_5.eval2 (t : TM2_5) (z : Fin 5 → ℝ) : ℝ :=
  toReal t.c2_00 * (z 0 * z 0) + toReal t.c2_01 * (z 0 * z 1) +
  toReal t.c2_02 * (z 0 * z 2) + toReal t.c2_03 * (z 0 * z 3) +
  toReal t.c2_04 * (z 0 * z 4) +
  toReal t.c2_11 * (z 1 * z 1) + toReal t.c2_12 * (z 1 * z 2) +
  toReal t.c2_13 * (z 1 * z 3) + toReal t.c2_14 * (z 1 * z 4) +
  toReal t.c2_22 * (z 2 * z 2) + toReal t.c2_23 * (z 2 * z 3) +
  toReal t.c2_24 * (z 2 * z 4) +
  toReal t.c2_33 * (z 3 * z 3) + toReal t.c2_34 * (z 3 * z 4) +
  toReal t.c2_44 * (z 4 * z 4)

/-- Full polynomial evaluation of `TM2_5`. -/
noncomputable def TM2_5.evalPoly (t : TM2_5) (z : Fin 5 → ℝ) : ℝ :=
  t.eval0 + t.eval1 z + t.eval2 z

/-- Unconditional Taylor-model membership predicate on `[-1, 1]^5`. -/
def TM2_5.Mem (t : TM2_5) (f : (Fin 5 → ℝ) → ℝ) : Prop :=
  t.ok = true → t.allInRange = true ∧
    ∀ z : Fin 5 → ℝ, (∀ i, |z i| ≤ 1) → |f z - t.evalPoly z| ≤ radReal t.rad

/-- Sentinel unbounded `TM2_5`. -/
@[inline] def TM2_5.top : TM2_5 :=
  ⟨ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
   ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
   ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, 0, false⟩

/-- Construct a `TM2_5` with automatic range verification. -/
@[inline] def TM2_5.withCheck (t : TM2_5) (ok : Bool) : TM2_5 :=
  { t with ok := ok && t.allInRange }

/-- Constant `TM2_5`. -/
@[inline] def TM2_5.const (a : Nat) : TM2_5 :=
  TM2_5.withCheck
    ⟨a, ZERO, ZERO, ZERO, ZERO, ZERO,
     ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
     ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, 0, true⟩ true

/-- Convert an interval `MIv` into a constant-plus-radius `TM2_5`. -/
@[inline] def TM2_5.fromIv (I : MIv) : TM2_5 :=
  if I.ok then
    let (m, r) := I.midRad
    TM2_5.withCheck
      ⟨m, ZERO, ZERO, ZERO, ZERO, ZERO,
       ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
       ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, r, true⟩ true
  else TM2_5.top

/-- Affine coordinate variable `z ↦ mid + rad * z_ax` for `ax : Fin 5`. -/
@[inline] def TM2_5.var (ax : Fin 5) (mid halfW : Nat) : TM2_5 :=
  let c1_0 := if ax.val.beq 0 then halfW else ZERO
  let c1_1 := if ax.val.beq 1 then halfW else ZERO
  let c1_2 := if ax.val.beq 2 then halfW else ZERO
  let c1_3 := if ax.val.beq 3 then halfW else ZERO
  let c1_4 := if ax.val.beq 4 then halfW else ZERO
  TM2_5.withCheck
    ⟨mid, c1_0, c1_1, c1_2, c1_3, c1_4,
     ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
     ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, 0, true⟩ true

/-- L1 norm of homogeneous degree-0, 1, 2 parts of `TM2_5`. -/
@[inline] def TM2_5.mag0 (t : TM2_5) : Nat := nabs t.c0
@[inline] def TM2_5.mag1 (t : TM2_5) : Nat :=
  nabs t.c1_0 + nabs t.c1_1 + nabs t.c1_2 + nabs t.c1_3 + nabs t.c1_4
@[inline] def TM2_5.mag2 (t : TM2_5) : Nat :=
  nabs t.c2_00 + nabs t.c2_01 + nabs t.c2_02 + nabs t.c2_03 + nabs t.c2_04 +
  nabs t.c2_11 + nabs t.c2_12 + nabs t.c2_13 + nabs t.c2_14 +
  nabs t.c2_22 + nabs t.c2_23 + nabs t.c2_24 +
  nabs t.c2_33 + nabs t.c2_34 + nabs t.c2_44

/-- Sharp interval enclosure of `TM2_5` over `[-1, 1]^5` (uses `z_i^2 ∈ [0, 1]` on diagonals). -/
@[inline] def TM2_5.bound (t : TM2_5) : MIv :=
  if t.ok then
    let linOff := t.mag1 +
      nabs t.c2_01 + nabs t.c2_02 + nabs t.c2_03 + nabs t.c2_04 +
      nabs t.c2_12 + nabs t.c2_13 + nabs t.c2_14 +
      nabs t.c2_23 + nabs t.c2_24 + nabs t.c2_34
    let dPos := nposPart t.c2_00 + nposPart t.c2_11 + nposPart t.c2_22 +
      nposPart t.c2_33 + nposPart t.c2_44
    let dNeg := nnegPart t.c2_00 + nnegPart t.c2_11 + nnegPart t.c2_22 +
      nnegPart t.c2_33 + nnegPart t.c2_44
    let loSub := linOff + dNeg + t.rad
    let hiAdd := linOff + dPos + t.rad
    if loSub.ble t.c0 then
      MIv.mkChecked (t.c0 - loSub) (t.c0 + hiAdd) true
    else MIv.top
  else MIv.top

/-- Strictly positive check on `[-1, 1]^5`. -/
@[inline] def TM2_5.isPos (t : TM2_5) : Bool := t.bound.isPos

/-- Exact negation of `TM2_5`. -/
@[inline] def TM2_5.neg (t : TM2_5) : TM2_5 :=
  if t.ok then
    TM2_5.withCheck
      ⟨nneg t.c0,
       nneg t.c1_0, nneg t.c1_1, nneg t.c1_2, nneg t.c1_3, nneg t.c1_4,
       nneg t.c2_00, nneg t.c2_01, nneg t.c2_02, nneg t.c2_03, nneg t.c2_04,
       nneg t.c2_11, nneg t.c2_12, nneg t.c2_13, nneg t.c2_14,
       nneg t.c2_22, nneg t.c2_23, nneg t.c2_24,
       nneg t.c2_33, nneg t.c2_34, nneg t.c2_44,
       t.rad, true⟩ true
  else TM2_5.top

/-- Exact addition of `TM2_5`. -/
@[inline] def TM2_5.add (a b : TM2_5) : TM2_5 :=
  if a.ok && b.ok then
    TM2_5.withCheck
      ⟨nadd a.c0 b.c0,
       nadd a.c1_0 b.c1_0, nadd a.c1_1 b.c1_1, nadd a.c1_2 b.c1_2,
       nadd a.c1_3 b.c1_3, nadd a.c1_4 b.c1_4,
       nadd a.c2_00 b.c2_00, nadd a.c2_01 b.c2_01, nadd a.c2_02 b.c2_02,
       nadd a.c2_03 b.c2_03, nadd a.c2_04 b.c2_04,
       nadd a.c2_11 b.c2_11, nadd a.c2_12 b.c2_12, nadd a.c2_13 b.c2_13, nadd a.c2_14 b.c2_14,
       nadd a.c2_22 b.c2_22, nadd a.c2_23 b.c2_23, nadd a.c2_24 b.c2_24,
       nadd a.c2_33 b.c2_33, nadd a.c2_34 b.c2_34, nadd a.c2_44 b.c2_44,
       a.rad + b.rad, true⟩ true
  else TM2_5.top

/-- Exact subtraction of `TM2_5`. -/
@[inline] def TM2_5.sub (a b : TM2_5) : TM2_5 :=
  if a.ok && b.ok then
    TM2_5.withCheck
      ⟨nsub a.c0 b.c0,
       nsub a.c1_0 b.c1_0, nsub a.c1_1 b.c1_1, nsub a.c1_2 b.c1_2,
       nsub a.c1_3 b.c1_3, nsub a.c1_4 b.c1_4,
       nsub a.c2_00 b.c2_00, nsub a.c2_01 b.c2_01, nsub a.c2_02 b.c2_02,
       nsub a.c2_03 b.c2_03, nsub a.c2_04 b.c2_04,
       nsub a.c2_11 b.c2_11, nsub a.c2_12 b.c2_12, nsub a.c2_13 b.c2_13, nsub a.c2_14 b.c2_14,
       nsub a.c2_22 b.c2_22, nsub a.c2_23 b.c2_23, nsub a.c2_24 b.c2_24,
       nsub a.c2_33 b.c2_33, nsub a.c2_34 b.c2_34, nsub a.c2_44 b.c2_44,
       a.rad + b.rad, true⟩ true
  else TM2_5.top

/-- Multiplication of `TM2_5` (`66` scalar `nmul`s + degree 3–4 remainder). -/
def TM2_5.mul (a b : TM2_5) : TM2_5 :=
  if a.ok && b.ok then
    let m1a := a.mag1; let m2a := a.mag2; let ma := a.mag0 + m1a + m2a
    let m1b := b.mag1; let m2b := b.mag2; let mb := b.mag0 + m1b + m2b
    let tail := rmulHi m1a m2b + rmulHi m2a m1b + rmulHi m2a m2b
    let rem := rmulHi ma b.rad + rmulHi mb a.rad + rmulHi a.rad b.rad
    TM2_5.withCheck
      ⟨nmul a.c0 b.c0,
       madd2 a.c0 b.c1_0 a.c1_0 b.c0,
       madd2 a.c0 b.c1_1 a.c1_1 b.c0,
       madd2 a.c0 b.c1_2 a.c1_2 b.c0,
       madd2 a.c0 b.c1_3 a.c1_3 b.c0,
       madd2 a.c0 b.c1_4 a.c1_4 b.c0,
       madd3 a.c0 b.c2_00 a.c2_00 b.c0 a.c1_0 b.c1_0,
       madd4 a.c0 b.c2_01 a.c2_01 b.c0 a.c1_0 b.c1_1 a.c1_1 b.c1_0,
       madd4 a.c0 b.c2_02 a.c2_02 b.c0 a.c1_0 b.c1_2 a.c1_2 b.c1_0,
       madd4 a.c0 b.c2_03 a.c2_03 b.c0 a.c1_0 b.c1_3 a.c1_3 b.c1_0,
       madd4 a.c0 b.c2_04 a.c2_04 b.c0 a.c1_0 b.c1_4 a.c1_4 b.c1_0,
       madd3 a.c0 b.c2_11 a.c2_11 b.c0 a.c1_1 b.c1_1,
       madd4 a.c0 b.c2_12 a.c2_12 b.c0 a.c1_1 b.c1_2 a.c1_2 b.c1_1,
       madd4 a.c0 b.c2_13 a.c2_13 b.c0 a.c1_1 b.c1_3 a.c1_3 b.c1_1,
       madd4 a.c0 b.c2_14 a.c2_14 b.c0 a.c1_1 b.c1_4 a.c1_4 b.c1_1,
       madd3 a.c0 b.c2_22 a.c2_22 b.c0 a.c1_2 b.c1_2,
       madd4 a.c0 b.c2_23 a.c2_23 b.c0 a.c1_2 b.c1_3 a.c1_3 b.c1_2,
       madd4 a.c0 b.c2_24 a.c2_24 b.c0 a.c1_2 b.c1_4 a.c1_4 b.c1_2,
       madd3 a.c0 b.c2_33 a.c2_33 b.c0 a.c1_3 b.c1_3,
       madd4 a.c0 b.c2_34 a.c2_34 b.c0 a.c1_3 b.c1_4 a.c1_4 b.c1_3,
       madd3 a.c0 b.c2_44 a.c2_44 b.c0 a.c1_4 b.c1_4,
       tail + rem + 66, true⟩ true
  else TM2_5.top

/-- Dedicated symmetric squaring of `TM2_5` (`36` scalar `nmul`s instead of `66`). -/
def TM2_5.sq (a : TM2_5) : TM2_5 :=
  if a.ok then
    let m1 := a.mag1; let m2 := a.mag2; let ma := a.mag0 + m1 + m2
    let tail := 2 * rmulHi m1 m2 + rmulHi m2 m2
    let rem := 2 * rmulHi ma a.rad + rmulHi a.rad a.rad
    TM2_5.withCheck
      ⟨nmul a.c0 a.c0,
       smul2 a.c0 a.c1_0, smul2 a.c0 a.c1_1, smul2 a.c0 a.c1_2,
       smul2 a.c0 a.c1_3, smul2 a.c0 a.c1_4,
       nadd (smul2 a.c0 a.c2_00) (nmul a.c1_0 a.c1_0),
       nadd (smul2 a.c0 a.c2_01) (smul2 a.c1_0 a.c1_1),
       nadd (smul2 a.c0 a.c2_02) (smul2 a.c1_0 a.c1_2),
       nadd (smul2 a.c0 a.c2_03) (smul2 a.c1_0 a.c1_3),
       nadd (smul2 a.c0 a.c2_04) (smul2 a.c1_0 a.c1_4),
       nadd (smul2 a.c0 a.c2_11) (nmul a.c1_1 a.c1_1),
       nadd (smul2 a.c0 a.c2_12) (smul2 a.c1_1 a.c1_2),
       nadd (smul2 a.c0 a.c2_13) (smul2 a.c1_1 a.c1_3),
       nadd (smul2 a.c0 a.c2_14) (smul2 a.c1_1 a.c1_4),
       nadd (smul2 a.c0 a.c2_22) (nmul a.c1_2 a.c1_2),
       nadd (smul2 a.c0 a.c2_23) (smul2 a.c1_2 a.c1_3),
       nadd (smul2 a.c0 a.c2_24) (smul2 a.c1_2 a.c1_4),
       nadd (smul2 a.c0 a.c2_33) (nmul a.c1_3 a.c1_3),
       nadd (smul2 a.c0 a.c2_34) (smul2 a.c1_3 a.c1_4),
       nadd (smul2 a.c0 a.c2_44) (nmul a.c1_4 a.c1_4),
       tail + rem + 66, true⟩ true
  else TM2_5.top

/-- Scalar multiplication of `TM2_5` by an offset-binary constant `s` (`21` `nmul`s). -/
def TM2_5.scale (s : Nat) (a : TM2_5) : TM2_5 :=
  if a.ok && inRange s then
    TM2_5.withCheck
      ⟨nmul s a.c0,
       nmul s a.c1_0, nmul s a.c1_1, nmul s a.c1_2, nmul s a.c1_3, nmul s a.c1_4,
       nmul s a.c2_00, nmul s a.c2_01, nmul s a.c2_02, nmul s a.c2_03, nmul s a.c2_04,
       nmul s a.c2_11, nmul s a.c2_12, nmul s a.c2_13, nmul s a.c2_14,
       nmul s a.c2_22, nmul s a.c2_23, nmul s a.c2_24,
       nmul s a.c2_33, nmul s a.c2_34, nmul s a.c2_44,
       rmulHi (nabs s) a.rad + 21, true⟩ true
  else TM2_5.top

/-- Generic degree-2 Taylor composition: `c0 + c1*(t - m) + c2*(t - m)^2 + rem`. -/
def TM2_5.compT2 (t : TM2_5) (m : Nat) (c0 c1 c2 rem : MIv) : TM2_5 :=
  let d := t.sub (TM2_5.const m)
  let d2 := d.sq
  (((TM2_5.fromIv c0).add ((TM2_5.fromIv c1).mul d)).add
    ((TM2_5.fromIv c2).mul d2)).add (TM2_5.fromIv rem)

/-- Interval evaluation of `invT2 m x = 1/m - (x-m)/m^2 + (x-m)^2/m^3`. -/
@[inline] def invT2Iv (im1 im2 im3 mIv xIv : MIv) : MIv :=
  let d := xIv.sub mIv
  (im1.sub (d.mul im2)).add (d.sq.mul im3)

/-- Exact monotone endpoint `TM2_5` reciprocal `t⁻¹`. -/
def TM2_5.inv (t : TM2_5) : TM2_5 :=
  let I := t.bound
  if t.ok && I.ok && (BIAS + 1).ble I.lo && I.lo.ble t.c0 && t.c0.ble I.hi then
    let mIv := MIv.const t.c0
    let aIv := MIv.const I.lo
    let bIv := MIv.const I.hi
    let im1 := mIv.inv
    let im2 := im1.sq
    let im3 := im2.mul im1
    let ra := aIv.inv.sub (invT2Iv im1 im2 im3 mIv aIv)
    let rb := bIv.inv.sub (invT2Iv im1 im2 im3 mIv bIv)
    let rem := rb.join ra
    t.compT2 t.c0 im1 im2.neg im3 rem
  else TM2_5.top

/-- Interval evaluation of `invCubeT2 m x = 1/m^3 - 3(x-m)/m^4 + 6(x-m)^2/m^5`. -/
@[inline] def invCubeT2Iv (c0 c1 c2 mIv xIv : MIv) : MIv :=
  let d := xIv.sub mIv
  (c0.add (c1.mul d)).add (c2.mul d.sq)

/-- Exact monotone endpoint `TM2_5` inverse cube `(t⁻¹)^3`. -/
def TM2_5.invCube (t : TM2_5) : TM2_5 :=
  let I := t.bound
  if t.ok && I.ok && (BIAS + 1).ble I.lo && I.lo.ble t.c0 && t.c0.ble I.hi then
    let mIv := MIv.const t.c0
    let aIv := MIv.const I.lo
    let bIv := MIv.const I.hi
    let im1 := mIv.inv
    let im3 := mIv.invCube
    let im4 := im3.mul im1
    let im5 := im4.mul im1
    let k3 := MIv.const (BIAS + 3 * SCALE)
    let k6 := MIv.const (BIAS + 6 * SCALE)
    let c1 := (k3.mul im4).neg
    let c2 := k6.mul im5
    let ra := aIv.invCube.sub (invCubeT2Iv im3 c1 c2 mIv aIv)
    let rb := bIv.invCube.sub (invCubeT2Iv im3 c1 c2 mIv bIv)
    let rem := rb.join ra
    t.compT2 t.c0 im3 c1 c2 rem
  else TM2_5.top

/-- Interval evaluation of `sqrtT2 m x = √m + (x-m)/(2√m) - (x-m)^2/(8 m √m)`. -/
@[inline] def sqrtT2Iv (c0 c1 c2 mIv xIv : MIv) : MIv :=
  let d := xIv.sub mIv
  (c0.add (c1.mul d)).add (c2.mul d.sq)

/-- Exact monotone endpoint `TM2_5` square root `√t` (valid down to `a = 0`). -/
def TM2_5.sqrtExact (t : TM2_5) : TM2_5 :=
  let I := t.bound
  if t.ok && I.ok && (BIAS + 1).ble I.hi then
    let a := if BIAS.ble I.lo then I.lo else BIAS
    let b := I.hi
    let m := if (BIAS + 1).ble t.c0 && a.ble t.c0 && t.c0.ble b then t.c0
             else (a + b + 1) >>> 1
    if (BIAS + 1).ble m && a.ble m && m.ble b then
      let mIv := MIv.const m
      let aIv := MIv.const a
      let bIv := MIv.const b
      let sm := mIv.sqrt
      let k2 := MIv.const (BIAS + 2 * SCALE)
      let k8 := MIv.const (BIAS + 8 * SCALE)
      let c1 := (k2.mul sm).inv
      let c2 := ((k8.mul sm).mul mIv).inv.neg
      let ra := aIv.sqrt.sub (sqrtT2Iv sm c1 c2 mIv aIv)
      let rb := bIv.sqrt.sub (sqrtT2Iv sm c1 c2 mIv bIv)
      let rem := ra.join rb
      t.compT2 m sm c1 c2 rem
    else TM2_5.top
  else TM2_5.top

/-! #### Soundness Theorems for `TM2_5` -/

private lemma TM2_5.eval0_abs_le (t : TM2_5) : |t.eval0| ≤ radReal t.mag0 := by
  unfold TM2_5.eval0 TM2_5.mag0; rw [nabs_toReal]

private lemma TM2_5.eval1_abs_le (t : TM2_5) {z : Fin 5 → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    |t.eval1 z| ≤ radReal t.mag1 := by
  unfold TM2_5.eval1 TM2_5.mag1
  simp only [radReal_add, nabs_toReal]
  have h0 := abs_mul_le_of_le_one (c := toReal t.c1_0) (hz 0)
  have h1 := abs_mul_le_of_le_one (c := toReal t.c1_1) (hz 1)
  have h2 := abs_mul_le_of_le_one (c := toReal t.c1_2) (hz 2)
  have h3 := abs_mul_le_of_le_one (c := toReal t.c1_3) (hz 3)
  have h4 := abs_mul_le_of_le_one (c := toReal t.c1_4) (hz 4)
  have ht := abs_add_le (toReal t.c1_0 * z 0 + toReal t.c1_1 * z 1 + toReal t.c1_2 * z 2 +
      toReal t.c1_3 * z 3) (toReal t.c1_4 * z 4)
  have ht1 := abs_add_le (toReal t.c1_0 * z 0 + toReal t.c1_1 * z 1 + toReal t.c1_2 * z 2)
      (toReal t.c1_3 * z 3)
  have ht2 := abs_add_le (toReal t.c1_0 * z 0 + toReal t.c1_1 * z 1) (toReal t.c1_2 * z 2)
  have ht3 := abs_add_le (toReal t.c1_0 * z 0) (toReal t.c1_1 * z 1)
  linarith only [h0, h1, h2, h3, h4, ht, ht1, ht2, ht3]

private lemma abs_sum5_le (a b c d e : ℝ) :
    |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  have h1 := abs_add_le (a + b + c + d) e
  have h2 := abs_add_le (a + b + c) d
  have h3 := abs_add_le (a + b) c
  have h4 := abs_add_le a b
  linarith only [h1, h2, h3, h4]

private lemma abs_sum15_le
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : ℝ) :
    |x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14| ≤
      |x0| + |x1| + |x2| + |x3| + |x4| + |x5| + |x6| + |x7| + |x8| + |x9| +
      |x10| + |x11| + |x12| + |x13| + |x14| := by
  have heq : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14 =
      (x0 + x1 + x2 + x3 + x4) + (x5 + x6 + x7 + x8 + x9) + (x10 + x11 + x12 + x13 + x14) := by
    ring
  rw [heq]
  have h1 := abs_add_le ((x0 + x1 + x2 + x3 + x4) + (x5 + x6 + x7 + x8 + x9))
      (x10 + x11 + x12 + x13 + x14)
  have h2 := abs_add_le (x0 + x1 + x2 + x3 + x4) (x5 + x6 + x7 + x8 + x9)
  have ha := abs_sum5_le x0 x1 x2 x3 x4
  have hb := abs_sum5_le x5 x6 x7 x8 x9
  have hc := abs_sum5_le x10 x11 x12 x13 x14
  linarith only [h1, h2, ha, hb, hc]

private lemma TM2_5.eval2_abs_le (t : TM2_5) {z : Fin 5 → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    |t.eval2 z| ≤ radReal t.mag2 := by
  unfold TM2_5.eval2 TM2_5.mag2
  simp only [radReal_add, nabs_toReal]
  have hsum := abs_sum15_le
    (toReal t.c2_00 * (z 0 * z 0)) (toReal t.c2_01 * (z 0 * z 1))
    (toReal t.c2_02 * (z 0 * z 2)) (toReal t.c2_03 * (z 0 * z 3))
    (toReal t.c2_04 * (z 0 * z 4)) (toReal t.c2_11 * (z 1 * z 1))
    (toReal t.c2_12 * (z 1 * z 2)) (toReal t.c2_13 * (z 1 * z 3))
    (toReal t.c2_14 * (z 1 * z 4)) (toReal t.c2_22 * (z 2 * z 2))
    (toReal t.c2_23 * (z 2 * z 3)) (toReal t.c2_24 * (z 2 * z 4))
    (toReal t.c2_33 * (z 3 * z 3)) (toReal t.c2_34 * (z 3 * z 4))
    (toReal t.c2_44 * (z 4 * z 4))
  have h00 := abs_mul2_le_of_le_one (c := toReal t.c2_00) (hz 0) (hz 0)
  have h01 := abs_mul2_le_of_le_one (c := toReal t.c2_01) (hz 0) (hz 1)
  have h02 := abs_mul2_le_of_le_one (c := toReal t.c2_02) (hz 0) (hz 2)
  have h03 := abs_mul2_le_of_le_one (c := toReal t.c2_03) (hz 0) (hz 3)
  have h04 := abs_mul2_le_of_le_one (c := toReal t.c2_04) (hz 0) (hz 4)
  have h11 := abs_mul2_le_of_le_one (c := toReal t.c2_11) (hz 1) (hz 1)
  have h12 := abs_mul2_le_of_le_one (c := toReal t.c2_12) (hz 1) (hz 2)
  have h13 := abs_mul2_le_of_le_one (c := toReal t.c2_13) (hz 1) (hz 3)
  have h14 := abs_mul2_le_of_le_one (c := toReal t.c2_14) (hz 1) (hz 4)
  have h22 := abs_mul2_le_of_le_one (c := toReal t.c2_22) (hz 2) (hz 2)
  have h23 := abs_mul2_le_of_le_one (c := toReal t.c2_23) (hz 2) (hz 3)
  have h24 := abs_mul2_le_of_le_one (c := toReal t.c2_24) (hz 2) (hz 4)
  have h33 := abs_mul2_le_of_le_one (c := toReal t.c2_33) (hz 3) (hz 3)
  have h34 := abs_mul2_le_of_le_one (c := toReal t.c2_34) (hz 3) (hz 4)
  have h44 := abs_mul2_le_of_le_one (c := toReal t.c2_44) (hz 4) (hz 4)
  linarith only [hsum, h00, h01, h02, h03, h04, h11, h12, h13, h14, h22, h23, h24, h33, h34, h44]

private lemma TM2_5.evalPoly_abs_le (t : TM2_5) {z : Fin 5 → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    |t.evalPoly z| ≤ radReal (t.mag0 + t.mag1 + t.mag2) := by
  unfold TM2_5.evalPoly
  simp only [radReal_add]
  have h0 := t.eval0_abs_le
  have h1 := t.eval1_abs_le hz
  have h2 := t.eval2_abs_le hz
  have ht1 := abs_add_le (t.eval0 + t.eval1 z) (t.eval2 z)
  have ht2 := abs_add_le t.eval0 (t.eval1 z)
  linarith only [h0, h1, h2, ht1, ht2]

private lemma TM2_5.allInRange_unpack {t : TM2_5} (h : t.allInRange = true) :
    inRange t.c0 = true ∧
    inRange t.c1_0 = true ∧ inRange t.c1_1 = true ∧ inRange t.c1_2 = true ∧
    inRange t.c1_3 = true ∧ inRange t.c1_4 = true ∧
    inRange t.c2_00 = true ∧ inRange t.c2_01 = true ∧ inRange t.c2_02 = true ∧
    inRange t.c2_03 = true ∧ inRange t.c2_04 = true ∧
    inRange t.c2_11 = true ∧ inRange t.c2_12 = true ∧ inRange t.c2_13 = true ∧
    inRange t.c2_14 = true ∧
    inRange t.c2_22 = true ∧ inRange t.c2_23 = true ∧ inRange t.c2_24 = true ∧
    inRange t.c2_33 = true ∧ inRange t.c2_34 = true ∧ inRange t.c2_44 = true := by
  unfold TM2_5.allInRange at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20⟩

lemma TM2_5.top_sound (f : (Fin 5 → ℝ) → ℝ) : TM2_5.top.Mem f := by
  intro h; simp [TM2_5.top] at h

private lemma TM2_5.withCheck_mem {p : TM2_5} {ok : Bool} {f : (Fin 5 → ℝ) → ℝ}
    (h : ok = true → p.allInRange = true →
      ∀ z : Fin 5 → ℝ, (∀ i, |z i| ≤ 1) → |f z - p.evalPoly z| ≤ radReal p.rad) :
    (TM2_5.withCheck p ok).Mem f := by
  intro hok
  unfold TM2_5.withCheck at hok ⊢
  simp only [Bool.and_eq_true] at hok
  have hr : ({ p with ok := ok && p.allInRange } : TM2_5).allInRange = p.allInRange := by
    cases p; rfl
  have hev : ∀ z, ({ p with ok := ok && p.allInRange } : TM2_5).evalPoly z = p.evalPoly z := by
    intro z; cases p; rfl
  have hrad : ({ p with ok := ok && p.allInRange } : TM2_5).rad = p.rad := by cases p; rfl
  rw [hr]
  refine ⟨hok.2, fun z hz => ?_⟩
  rw [hev, hrad]
  exact h hok.1 hok.2 z hz

lemma TM2_5.const_sound (a : Nat) : (TM2_5.const a).Mem (fun _ => toReal a) := by
  unfold TM2_5.const
  apply TM2_5.withCheck_mem
  intro _ _ z _
  simp [TM2_5.evalPoly, TM2_5.eval0, TM2_5.eval1, TM2_5.eval2, toReal_zero, radReal_zero]

lemma TM2_5.fromIv_sound {I : MIv} {f : (Fin 5 → ℝ) → ℝ}
    (hI : ∀ z : Fin 5 → ℝ, (∀ i, |z i| ≤ 1) → I.Mem (f z)) :
    (TM2_5.fromIv I).Mem f := by
  unfold TM2_5.fromIv
  by_cases h1 : I.ok = true
  · simp only [h1, ↓reduceIte]
    apply TM2_5.withCheck_mem
    intro _ _ z hz
    have hm := (MIv.midRad_sound (hI z hz) h1).2
    simpa [TM2_5.evalPoly, TM2_5.eval0, TM2_5.eval1, TM2_5.eval2, toReal_zero] using hm
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    exact TM2_5.top_sound f

lemma TM2_5.var_sound (ax : Fin 5) (mid halfW : Nat) :
    (TM2_5.var ax mid halfW).Mem (fun z => toReal mid + toReal halfW * z ax) := by
  unfold TM2_5.var
  apply TM2_5.withCheck_mem
  intro _ _ z _
  fin_cases ax <;>
    simp [TM2_5.evalPoly, TM2_5.eval0, TM2_5.eval1, TM2_5.eval2, toReal_zero, radReal_zero]

lemma TM2_5.bound_sound {t : TM2_5} {f : (Fin 5 → ℝ) → ℝ} (ht : t.Mem f)
    {z : Fin 5 → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    t.bound.Mem (f z) := by
  intro hok
  unfold TM2_5.bound at hok ⊢
  by_cases h1 : t.ok = true
  · simp only [h1, ↓reduceIte] at hok ⊢
    rcases ht h1 with ⟨_, hrad⟩
    have hfz := abs_le.mp (hrad z hz)
    set linOff := t.mag1 +
      nabs t.c2_01 + nabs t.c2_02 + nabs t.c2_03 + nabs t.c2_04 +
      nabs t.c2_12 + nabs t.c2_13 + nabs t.c2_14 +
      nabs t.c2_23 + nabs t.c2_24 + nabs t.c2_34
    set dPos := nposPart t.c2_00 + nposPart t.c2_11 + nposPart t.c2_22 +
      nposPart t.c2_33 + nposPart t.c2_44
    set dNeg := nnegPart t.c2_00 + nnegPart t.c2_11 + nnegPart t.c2_22 +
      nnegPart t.c2_33 + nnegPart t.c2_44
    by_cases h2 : (linOff + dNeg + t.rad).ble t.c0 = true
    · simp only [h2, ↓reduceIte, MIv.mkChecked, Bool.true_and, Bool.and_eq_true] at hok ⊢
      have hle : linOff + dNeg + t.rad ≤ t.c0 := Nat.ble_eq.mp h2
      have h1_abs := abs_le.mp (t.eval1_abs_le hz)
      have h01 := abs_le.mp (abs_mul2_le_of_le_one (c := toReal t.c2_01) (hz 0) (hz 1))
      have h02 := abs_le.mp (abs_mul2_le_of_le_one (c := toReal t.c2_02) (hz 0) (hz 2))
      have h03 := abs_le.mp (abs_mul2_le_of_le_one (c := toReal t.c2_03) (hz 0) (hz 3))
      have h04 := abs_le.mp (abs_mul2_le_of_le_one (c := toReal t.c2_04) (hz 0) (hz 4))
      have h12 := abs_le.mp (abs_mul2_le_of_le_one (c := toReal t.c2_12) (hz 1) (hz 2))
      have h13 := abs_le.mp (abs_mul2_le_of_le_one (c := toReal t.c2_13) (hz 1) (hz 3))
      have h14 := abs_le.mp (abs_mul2_le_of_le_one (c := toReal t.c2_14) (hz 1) (hz 4))
      have h23 := abs_le.mp (abs_mul2_le_of_le_one (c := toReal t.c2_23) (hz 2) (hz 3))
      have h24 := abs_le.mp (abs_mul2_le_of_le_one (c := toReal t.c2_24) (hz 2) (hz 4))
      have h34 := abs_le.mp (abs_mul2_le_of_le_one (c := toReal t.c2_34) (hz 3) (hz 4))
      have d00 := diag_sq_bounds t.c2_00 (hz 0)
      have d11 := diag_sq_bounds t.c2_11 (hz 1)
      have d22 := diag_sq_bounds t.c2_22 (hz 2)
      have d33 := diag_sq_bounds t.c2_33 (hz 3)
      have d44 := diag_sq_bounds t.c2_44 (hz 4)
      refine ⟨hok.1.1, hok.1.2, ?_, ?_⟩
      · rw [toReal_sub_rad hle]
        dsimp only [linOff, dNeg, TM2_5.evalPoly, TM2_5.eval0, TM2_5.eval2] at hfz ⊢
        simp only [radReal_add, nabs_toReal]
        linarith only [hfz.1, h1_abs.1, h01.1, h02.1, h03.1, h04.1, h12.1, h13.1, h14.1,
          h23.1, h24.1, h34.1, d00.1, d11.1, d22.1, d33.1, d44.1]
      · rw [toReal_add_rad]
        dsimp only [linOff, dPos, TM2_5.evalPoly, TM2_5.eval0, TM2_5.eval2] at hfz ⊢
        simp only [radReal_add, nabs_toReal]
        linarith only [hfz.2, h1_abs.2, h01.2, h02.2, h03.2, h04.2, h12.2, h13.2, h14.2,
          h23.2, h24.2, h34.2, d00.2, d11.2, d22.2, d33.2, d44.2]
    · simp [h2, MIv.top] at hok
  · simp [h1, MIv.top] at hok

lemma TM2_5.isPos_sound {t : TM2_5} {f : (Fin 5 → ℝ) → ℝ} (ht : t.Mem f)
    (hp : t.isPos = true) {z : Fin 5 → ℝ} (hz : ∀ i, |z i| ≤ 1) : 0 < f z :=
  MIv.isPos_sound (t.bound_sound ht hz) hp

lemma TM2_5.neg_sound {t : TM2_5} {f : (Fin 5 → ℝ) → ℝ} (ht : t.Mem f) :
    t.neg.Mem (fun z => -f z) := by
  unfold TM2_5.neg
  by_cases h1 : t.ok = true
  · simp only [h1, ↓reduceIte]
    apply TM2_5.withCheck_mem
    intro _ _ z hz
    rcases ht h1 with ⟨hr, hrad⟩
    rcases TM2_5.allInRange_unpack hr with
      ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10,
       r11, r12, r13, r14, r15, r16, r17, r18, r19, r20⟩
    set p : TM2_5 :=
      ⟨nneg t.c0, nneg t.c1_0, nneg t.c1_1, nneg t.c1_2, nneg t.c1_3, nneg t.c1_4,
       nneg t.c2_00, nneg t.c2_01, nneg t.c2_02, nneg t.c2_03, nneg t.c2_04,
       nneg t.c2_11, nneg t.c2_12, nneg t.c2_13, nneg t.c2_14,
       nneg t.c2_22, nneg t.c2_23, nneg t.c2_24,
       nneg t.c2_33, nneg t.c2_34, nneg t.c2_44, t.rad, true⟩
    have heq : p.evalPoly z = -t.evalPoly z := by
      dsimp only [p, TM2_5.evalPoly, TM2_5.eval0, TM2_5.eval1, TM2_5.eval2]
      rw [nneg_toReal (nneg_inRange r0).1, nneg_toReal (nneg_inRange r1).1,
        nneg_toReal (nneg_inRange r2).1, nneg_toReal (nneg_inRange r3).1,
        nneg_toReal (nneg_inRange r4).1, nneg_toReal (nneg_inRange r5).1,
        nneg_toReal (nneg_inRange r6).1, nneg_toReal (nneg_inRange r7).1,
        nneg_toReal (nneg_inRange r8).1, nneg_toReal (nneg_inRange r9).1,
        nneg_toReal (nneg_inRange r10).1, nneg_toReal (nneg_inRange r11).1,
        nneg_toReal (nneg_inRange r12).1, nneg_toReal (nneg_inRange r13).1,
        nneg_toReal (nneg_inRange r14).1, nneg_toReal (nneg_inRange r15).1,
        nneg_toReal (nneg_inRange r16).1, nneg_toReal (nneg_inRange r17).1,
        nneg_toReal (nneg_inRange r18).1, nneg_toReal (nneg_inRange r19).1,
        nneg_toReal (nneg_inRange r20).1]
      ring
    change |-f z - p.evalPoly z| ≤ radReal t.rad
    have heq' : -f z - p.evalPoly z = -(f z - t.evalPoly z) := by rw [heq]; ring
    rw [heq', abs_neg]
    exact hrad z hz
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    exact TM2_5.top_sound _

lemma TM2_5.add_sound {a b : TM2_5} {f g : (Fin 5 → ℝ) → ℝ}
    (ha : a.Mem f) (hb : b.Mem g) : (a.add b).Mem (fun z => f z + g z) := by
  unfold TM2_5.add
  by_cases h1 : (a.ok && b.ok) = true
  · simp only [h1, ↓reduceIte]
    apply TM2_5.withCheck_mem
    intro _ _ z hz
    simp only [Bool.and_eq_true] at h1
    rcases ha h1.1 with ⟨ra, hra⟩
    rcases hb h1.2 with ⟨rb, hrb⟩
    rcases TM2_5.allInRange_unpack ra with
      ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
       a15, a16, a17, a18, a19, a20⟩
    rcases TM2_5.allInRange_unpack rb with
      ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14,
       b15, b16, b17, b18, b19, b20⟩
    set p : TM2_5 :=
      ⟨nadd a.c0 b.c0,
       nadd a.c1_0 b.c1_0, nadd a.c1_1 b.c1_1, nadd a.c1_2 b.c1_2,
       nadd a.c1_3 b.c1_3, nadd a.c1_4 b.c1_4,
       nadd a.c2_00 b.c2_00, nadd a.c2_01 b.c2_01, nadd a.c2_02 b.c2_02,
       nadd a.c2_03 b.c2_03, nadd a.c2_04 b.c2_04,
       nadd a.c2_11 b.c2_11, nadd a.c2_12 b.c2_12, nadd a.c2_13 b.c2_13, nadd a.c2_14 b.c2_14,
       nadd a.c2_22 b.c2_22, nadd a.c2_23 b.c2_23, nadd a.c2_24 b.c2_24,
       nadd a.c2_33 b.c2_33, nadd a.c2_34 b.c2_34, nadd a.c2_44 b.c2_44,
       a.rad + b.rad, true⟩
    have heq : p.evalPoly z = a.evalPoly z + b.evalPoly z := by
      dsimp only [p, TM2_5.evalPoly, TM2_5.eval0, TM2_5.eval1, TM2_5.eval2]
      rw [nadd_toReal (nadd_valid_of_inRange a0 b0), nadd_toReal (nadd_valid_of_inRange a1 b1),
        nadd_toReal (nadd_valid_of_inRange a2 b2), nadd_toReal (nadd_valid_of_inRange a3 b3),
        nadd_toReal (nadd_valid_of_inRange a4 b4), nadd_toReal (nadd_valid_of_inRange a5 b5),
        nadd_toReal (nadd_valid_of_inRange a6 b6), nadd_toReal (nadd_valid_of_inRange a7 b7),
        nadd_toReal (nadd_valid_of_inRange a8 b8), nadd_toReal (nadd_valid_of_inRange a9 b9),
        nadd_toReal (nadd_valid_of_inRange a10 b10), nadd_toReal (nadd_valid_of_inRange a11 b11),
        nadd_toReal (nadd_valid_of_inRange a12 b12), nadd_toReal (nadd_valid_of_inRange a13 b13),
        nadd_toReal (nadd_valid_of_inRange a14 b14), nadd_toReal (nadd_valid_of_inRange a15 b15),
        nadd_toReal (nadd_valid_of_inRange a16 b16), nadd_toReal (nadd_valid_of_inRange a17 b17),
        nadd_toReal (nadd_valid_of_inRange a18 b18), nadd_toReal (nadd_valid_of_inRange a19 b19),
        nadd_toReal (nadd_valid_of_inRange a20 b20)]
      ring
    change |f z + g z - p.evalPoly z| ≤ radReal (a.rad + b.rad)
    have heq' : f z + g z - p.evalPoly z = (f z - a.evalPoly z) + (g z - b.evalPoly z) := by
      rw [heq]; ring
    rw [heq', radReal_add]
    exact (abs_add_le _ _).trans (add_le_add (hra z hz) (hrb z hz))
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    exact TM2_5.top_sound _

lemma TM2_5.sub_sound {a b : TM2_5} {f g : (Fin 5 → ℝ) → ℝ}
    (ha : a.Mem f) (hb : b.Mem g) : (a.sub b).Mem (fun z => f z - g z) := by
  unfold TM2_5.sub
  by_cases h1 : (a.ok && b.ok) = true
  · simp only [h1, ↓reduceIte]
    apply TM2_5.withCheck_mem
    intro _ _ z hz
    simp only [Bool.and_eq_true] at h1
    rcases ha h1.1 with ⟨ra, hra⟩
    rcases hb h1.2 with ⟨rb, hrb⟩
    rcases TM2_5.allInRange_unpack ra with
      ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
       a15, a16, a17, a18, a19, a20⟩
    rcases TM2_5.allInRange_unpack rb with
      ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14,
       b15, b16, b17, b18, b19, b20⟩
    set p : TM2_5 :=
      ⟨nsub a.c0 b.c0,
       nsub a.c1_0 b.c1_0, nsub a.c1_1 b.c1_1, nsub a.c1_2 b.c1_2,
       nsub a.c1_3 b.c1_3, nsub a.c1_4 b.c1_4,
       nsub a.c2_00 b.c2_00, nsub a.c2_01 b.c2_01, nsub a.c2_02 b.c2_02,
       nsub a.c2_03 b.c2_03, nsub a.c2_04 b.c2_04,
       nsub a.c2_11 b.c2_11, nsub a.c2_12 b.c2_12, nsub a.c2_13 b.c2_13, nsub a.c2_14 b.c2_14,
       nsub a.c2_22 b.c2_22, nsub a.c2_23 b.c2_23, nsub a.c2_24 b.c2_24,
       nsub a.c2_33 b.c2_33, nsub a.c2_34 b.c2_34, nsub a.c2_44 b.c2_44,
       a.rad + b.rad, true⟩
    have heq : p.evalPoly z = a.evalPoly z - b.evalPoly z := by
      dsimp only [p, TM2_5.evalPoly, TM2_5.eval0, TM2_5.eval1, TM2_5.eval2]
      rw [nsub_toReal (nsub_valid_of_inRange a0 b0), nsub_toReal (nsub_valid_of_inRange a1 b1),
        nsub_toReal (nsub_valid_of_inRange a2 b2), nsub_toReal (nsub_valid_of_inRange a3 b3),
        nsub_toReal (nsub_valid_of_inRange a4 b4), nsub_toReal (nsub_valid_of_inRange a5 b5),
        nsub_toReal (nsub_valid_of_inRange a6 b6), nsub_toReal (nsub_valid_of_inRange a7 b7),
        nsub_toReal (nsub_valid_of_inRange a8 b8), nsub_toReal (nsub_valid_of_inRange a9 b9),
        nsub_toReal (nsub_valid_of_inRange a10 b10), nsub_toReal (nsub_valid_of_inRange a11 b11),
        nsub_toReal (nsub_valid_of_inRange a12 b12), nsub_toReal (nsub_valid_of_inRange a13 b13),
        nsub_toReal (nsub_valid_of_inRange a14 b14), nsub_toReal (nsub_valid_of_inRange a15 b15),
        nsub_toReal (nsub_valid_of_inRange a16 b16), nsub_toReal (nsub_valid_of_inRange a17 b17),
        nsub_toReal (nsub_valid_of_inRange a18 b18), nsub_toReal (nsub_valid_of_inRange a19 b19),
        nsub_toReal (nsub_valid_of_inRange a20 b20)]
      ring
    change |f z - g z - p.evalPoly z| ≤ radReal (a.rad + b.rad)
    have heq' : f z - g z - p.evalPoly z = (f z - a.evalPoly z) - (g z - b.evalPoly z) := by
      rw [heq]; ring
    rw [heq', radReal_add]
    exact (abs_sub _ _).trans (add_le_add (hra z hz) (hrb z hz))
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    exact TM2_5.top_sound _

lemma TM2_5.scale_sound (s : Nat) {a : TM2_5} {f : (Fin 5 → ℝ) → ℝ} (ha : a.Mem f) :
    (TM2_5.scale s a).Mem (fun z => toReal s * f z) := by
  unfold TM2_5.scale
  by_cases h1 : (a.ok && inRange s) = true
  · simp only [h1, ↓reduceIte]
    apply TM2_5.withCheck_mem
    intro _ _ z hz
    simp only [Bool.and_eq_true] at h1
    rcases ha h1.1 with ⟨ra, hra⟩
    rcases TM2_5.allInRange_unpack ra with
      ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
       a15, a16, a17, a18, a19, a20⟩
    set p : TM2_5 :=
      ⟨nmul s a.c0,
       nmul s a.c1_0, nmul s a.c1_1, nmul s a.c1_2, nmul s a.c1_3, nmul s a.c1_4,
       nmul s a.c2_00, nmul s a.c2_01, nmul s a.c2_02, nmul s a.c2_03, nmul s a.c2_04,
       nmul s a.c2_11, nmul s a.c2_12, nmul s a.c2_13, nmul s a.c2_14,
       nmul s a.c2_22, nmul s a.c2_23, nmul s a.c2_24,
       nmul s a.c2_33, nmul s a.c2_34, nmul s a.c2_44,
       rmulHi (nabs s) a.rad + 21, true⟩
    have hs := h1.2
    have hpe0 : |p.eval0 - toReal s * a.eval0| ≤ radReal 1 := (nmul_props hs a0).2
    have hpe1 : |p.eval1 z - toReal s * a.eval1 z| ≤ radReal 5 := by
      have hid : p.eval1 z - toReal s * a.eval1 z =
          (toReal (nmul s a.c1_0) - toReal s * toReal a.c1_0) * z 0 +
          (toReal (nmul s a.c1_1) - toReal s * toReal a.c1_1) * z 1 +
          (toReal (nmul s a.c1_2) - toReal s * toReal a.c1_2) * z 2 +
          (toReal (nmul s a.c1_3) - toReal s * toReal a.c1_3) * z 3 +
          (toReal (nmul s a.c1_4) - toReal s * toReal a.c1_4) * z 4 := by
        dsimp [p, TM2_5.eval1]; ring
      rw [hid]
      have hs5 := abs_sum5_le
        ((toReal (nmul s a.c1_0) - toReal s * toReal a.c1_0) * z 0)
        ((toReal (nmul s a.c1_1) - toReal s * toReal a.c1_1) * z 1)
        ((toReal (nmul s a.c1_2) - toReal s * toReal a.c1_2) * z 2)
        ((toReal (nmul s a.c1_3) - toReal s * toReal a.c1_3) * z 3)
        ((toReal (nmul s a.c1_4) - toReal s * toReal a.c1_4) * z 4)
      have e0 := (abs_mul_le_of_le_one (hz 0)).trans (nmul_props hs a1).2
      have e1 := (abs_mul_le_of_le_one (hz 1)).trans (nmul_props hs a2).2
      have e2 := (abs_mul_le_of_le_one (hz 2)).trans (nmul_props hs a3).2
      have e3 := (abs_mul_le_of_le_one (hz 3)).trans (nmul_props hs a4).2
      have e4 := (abs_mul_le_of_le_one (hz 4)).trans (nmul_props hs a5).2
      have hr5 : radReal 1 + radReal 1 + radReal 1 + radReal 1 + radReal 1 = radReal 5 := by
        simp only [← radReal_add]
      linarith only [hs5, e0, e1, e2, e3, e4, hr5]
    have hpe2 : |p.eval2 z - toReal s * a.eval2 z| ≤ radReal 15 := by
      have hid : p.eval2 z - toReal s * a.eval2 z =
          (toReal (nmul s a.c2_00) - toReal s * toReal a.c2_00) * (z 0 * z 0) +
          (toReal (nmul s a.c2_01) - toReal s * toReal a.c2_01) * (z 0 * z 1) +
          (toReal (nmul s a.c2_02) - toReal s * toReal a.c2_02) * (z 0 * z 2) +
          (toReal (nmul s a.c2_03) - toReal s * toReal a.c2_03) * (z 0 * z 3) +
          (toReal (nmul s a.c2_04) - toReal s * toReal a.c2_04) * (z 0 * z 4) +
          (toReal (nmul s a.c2_11) - toReal s * toReal a.c2_11) * (z 1 * z 1) +
          (toReal (nmul s a.c2_12) - toReal s * toReal a.c2_12) * (z 1 * z 2) +
          (toReal (nmul s a.c2_13) - toReal s * toReal a.c2_13) * (z 1 * z 3) +
          (toReal (nmul s a.c2_14) - toReal s * toReal a.c2_14) * (z 1 * z 4) +
          (toReal (nmul s a.c2_22) - toReal s * toReal a.c2_22) * (z 2 * z 2) +
          (toReal (nmul s a.c2_23) - toReal s * toReal a.c2_23) * (z 2 * z 3) +
          (toReal (nmul s a.c2_24) - toReal s * toReal a.c2_24) * (z 2 * z 4) +
          (toReal (nmul s a.c2_33) - toReal s * toReal a.c2_33) * (z 3 * z 3) +
          (toReal (nmul s a.c2_34) - toReal s * toReal a.c2_34) * (z 3 * z 4) +
          (toReal (nmul s a.c2_44) - toReal s * toReal a.c2_44) * (z 4 * z 4) := by
        dsimp [p, TM2_5.eval2]; ring
      rw [hid]
      have hs15 := abs_sum15_le
        ((toReal (nmul s a.c2_00) - toReal s * toReal a.c2_00) * (z 0 * z 0))
        ((toReal (nmul s a.c2_01) - toReal s * toReal a.c2_01) * (z 0 * z 1))
        ((toReal (nmul s a.c2_02) - toReal s * toReal a.c2_02) * (z 0 * z 2))
        ((toReal (nmul s a.c2_03) - toReal s * toReal a.c2_03) * (z 0 * z 3))
        ((toReal (nmul s a.c2_04) - toReal s * toReal a.c2_04) * (z 0 * z 4))
        ((toReal (nmul s a.c2_11) - toReal s * toReal a.c2_11) * (z 1 * z 1))
        ((toReal (nmul s a.c2_12) - toReal s * toReal a.c2_12) * (z 1 * z 2))
        ((toReal (nmul s a.c2_13) - toReal s * toReal a.c2_13) * (z 1 * z 3))
        ((toReal (nmul s a.c2_14) - toReal s * toReal a.c2_14) * (z 1 * z 4))
        ((toReal (nmul s a.c2_22) - toReal s * toReal a.c2_22) * (z 2 * z 2))
        ((toReal (nmul s a.c2_23) - toReal s * toReal a.c2_23) * (z 2 * z 3))
        ((toReal (nmul s a.c2_24) - toReal s * toReal a.c2_24) * (z 2 * z 4))
        ((toReal (nmul s a.c2_33) - toReal s * toReal a.c2_33) * (z 3 * z 3))
        ((toReal (nmul s a.c2_34) - toReal s * toReal a.c2_34) * (z 3 * z 4))
        ((toReal (nmul s a.c2_44) - toReal s * toReal a.c2_44) * (z 4 * z 4))
      have e00 := (abs_mul2_le_of_le_one (hz 0) (hz 0)).trans (nmul_props hs a6).2
      have e01 := (abs_mul2_le_of_le_one (hz 0) (hz 1)).trans (nmul_props hs a7).2
      have e02 := (abs_mul2_le_of_le_one (hz 0) (hz 2)).trans (nmul_props hs a8).2
      have e03 := (abs_mul2_le_of_le_one (hz 0) (hz 3)).trans (nmul_props hs a9).2
      have e04 := (abs_mul2_le_of_le_one (hz 0) (hz 4)).trans (nmul_props hs a10).2
      have e11 := (abs_mul2_le_of_le_one (hz 1) (hz 1)).trans (nmul_props hs a11).2
      have e12 := (abs_mul2_le_of_le_one (hz 1) (hz 2)).trans (nmul_props hs a12).2
      have e13 := (abs_mul2_le_of_le_one (hz 1) (hz 3)).trans (nmul_props hs a13).2
      have e14 := (abs_mul2_le_of_le_one (hz 1) (hz 4)).trans (nmul_props hs a14).2
      have e22 := (abs_mul2_le_of_le_one (hz 2) (hz 2)).trans (nmul_props hs a15).2
      have e23 := (abs_mul2_le_of_le_one (hz 2) (hz 3)).trans (nmul_props hs a16).2
      have e24 := (abs_mul2_le_of_le_one (hz 2) (hz 4)).trans (nmul_props hs a17).2
      have e33 := (abs_mul2_le_of_le_one (hz 3) (hz 3)).trans (nmul_props hs a18).2
      have e34 := (abs_mul2_le_of_le_one (hz 3) (hz 4)).trans (nmul_props hs a19).2
      have e44 := (abs_mul2_le_of_le_one (hz 4) (hz 4)).trans (nmul_props hs a20).2
      have hr15 : radReal 1 + radReal 1 + radReal 1 + radReal 1 + radReal 1 +
          radReal 1 + radReal 1 + radReal 1 + radReal 1 + radReal 1 +
          radReal 1 + radReal 1 + radReal 1 + radReal 1 + radReal 1 = radReal 15 := by
        simp only [← radReal_add]
      linarith only [hs15, e00, e01, e02, e03, e04, e11, e12, e13, e14, e22, e23, e24,
        e33, e34, e44, hr15]
    have hsplit : toReal s * f z - p.evalPoly z =
        toReal s * (f z - a.evalPoly z) -
        ((p.eval0 - toReal s * a.eval0) + (p.eval1 z - toReal s * a.eval1 z) +
         (p.eval2 z - toReal s * a.eval2 z)) := by
      dsimp [TM2_5.evalPoly]; ring
    change |toReal s * f z - p.evalPoly z| ≤ radReal (rmulHi (nabs s) a.rad + 21)
    rw [hsplit, radReal_add]
    have htri1 := abs_sub (toReal s * (f z - a.evalPoly z))
      ((p.eval0 - toReal s * a.eval0) + (p.eval1 z - toReal s * a.eval1 z) +
       (p.eval2 z - toReal s * a.eval2 z))
    have htri2 := abs_add_le ((p.eval0 - toReal s * a.eval0) + (p.eval1 z - toReal s * a.eval1 z))
      (p.eval2 z - toReal s * a.eval2 z)
    have htri3 := abs_add_le (p.eval0 - toReal s * a.eval0) (p.eval1 z - toReal s * a.eval1 z)
    have hrem : |toReal s * (f z - a.evalPoly z)| ≤ radReal (rmulHi (nabs s) a.rad) := by
      rw [abs_mul, ← nabs_toReal]
      exact (mul_le_mul_of_nonneg_left (hra z hz) (radReal_nonneg _)).trans
        (le_rmulHi (nabs s) a.rad)
    have hr21 : radReal 1 + radReal 5 + radReal 15 = radReal 21 := by simp only [← radReal_add]
    linarith only [htri1, htri2, htri3, hrem, hpe0, hpe1, hpe2, hr21]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    exact TM2_5.top_sound _

lemma TM2_5.mul_sound {a b : TM2_5} {f g : (Fin 5 → ℝ) → ℝ}
    (ha : a.Mem f) (hb : b.Mem g) : (a.mul b).Mem (fun z => f z * g z) := by
  unfold TM2_5.mul
  by_cases h1 : (a.ok && b.ok) = true
  · simp only [h1, ↓reduceIte]
    apply TM2_5.withCheck_mem
    intro _ _ z hz
    simp only [Bool.and_eq_true] at h1
    rcases ha h1.1 with ⟨ra, hra⟩
    rcases hb h1.2 with ⟨rb, hrb⟩
    rcases TM2_5.allInRange_unpack ra with
      ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
       a15, a16, a17, a18, a19, a20⟩
    rcases TM2_5.allInRange_unpack rb with
      ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14,
       b15, b16, b17, b18, b19, b20⟩
    set tail := rmulHi a.mag1 b.mag2 + rmulHi a.mag2 b.mag1 + rmulHi a.mag2 b.mag2
    set rem := rmulHi (a.mag0 + a.mag1 + a.mag2) b.rad +
      rmulHi (b.mag0 + b.mag1 + b.mag2) a.rad + rmulHi a.rad b.rad
    set p : TM2_5 :=
      ⟨nmul a.c0 b.c0,
       madd2 a.c0 b.c1_0 a.c1_0 b.c0, madd2 a.c0 b.c1_1 a.c1_1 b.c0,
       madd2 a.c0 b.c1_2 a.c1_2 b.c0, madd2 a.c0 b.c1_3 a.c1_3 b.c0,
       madd2 a.c0 b.c1_4 a.c1_4 b.c0,
       madd3 a.c0 b.c2_00 a.c2_00 b.c0 a.c1_0 b.c1_0,
       madd4 a.c0 b.c2_01 a.c2_01 b.c0 a.c1_0 b.c1_1 a.c1_1 b.c1_0,
       madd4 a.c0 b.c2_02 a.c2_02 b.c0 a.c1_0 b.c1_2 a.c1_2 b.c1_0,
       madd4 a.c0 b.c2_03 a.c2_03 b.c0 a.c1_0 b.c1_3 a.c1_3 b.c1_0,
       madd4 a.c0 b.c2_04 a.c2_04 b.c0 a.c1_0 b.c1_4 a.c1_4 b.c1_0,
       madd3 a.c0 b.c2_11 a.c2_11 b.c0 a.c1_1 b.c1_1,
       madd4 a.c0 b.c2_12 a.c2_12 b.c0 a.c1_1 b.c1_2 a.c1_2 b.c1_1,
       madd4 a.c0 b.c2_13 a.c2_13 b.c0 a.c1_1 b.c1_3 a.c1_3 b.c1_1,
       madd4 a.c0 b.c2_14 a.c2_14 b.c0 a.c1_1 b.c1_4 a.c1_4 b.c1_1,
       madd3 a.c0 b.c2_22 a.c2_22 b.c0 a.c1_2 b.c1_2,
       madd4 a.c0 b.c2_23 a.c2_23 b.c0 a.c1_2 b.c1_3 a.c1_3 b.c1_2,
       madd4 a.c0 b.c2_24 a.c2_24 b.c0 a.c1_2 b.c1_4 a.c1_4 b.c1_2,
       madd3 a.c0 b.c2_33 a.c2_33 b.c0 a.c1_3 b.c1_3,
       madd4 a.c0 b.c2_34 a.c2_34 b.c0 a.c1_3 b.c1_4 a.c1_4 b.c1_3,
       madd3 a.c0 b.c2_44 a.c2_44 b.c0 a.c1_4 b.c1_4,
       tail + rem + 66, true⟩
    have hd0 : |p.eval0 - a.eval0 * b.eval0| ≤ radReal 1 := (nmul_props a0 b0).2
    have hd1 : |p.eval1 z - (a.eval0 * b.eval1 z + a.eval1 z * b.eval0)| ≤ radReal 10 := by
      have hid : p.eval1 z - (a.eval0 * b.eval1 z + a.eval1 z * b.eval0) =
          (toReal p.c1_0 - (toReal a.c0 * toReal b.c1_0 + toReal a.c1_0 * toReal b.c0)) * z 0 +
          (toReal p.c1_1 - (toReal a.c0 * toReal b.c1_1 + toReal a.c1_1 * toReal b.c0)) * z 1 +
          (toReal p.c1_2 - (toReal a.c0 * toReal b.c1_2 + toReal a.c1_2 * toReal b.c0)) * z 2 +
          (toReal p.c1_3 - (toReal a.c0 * toReal b.c1_3 + toReal a.c1_3 * toReal b.c0)) * z 3 +
          (toReal p.c1_4 - (toReal a.c0 * toReal b.c1_4 + toReal a.c1_4 * toReal b.c0)) * z 4 := by
        dsimp [TM2_5.eval0, TM2_5.eval1]; ring
      rw [hid]
      have hs5 := abs_sum5_le
        ((toReal p.c1_0 - (toReal a.c0 * toReal b.c1_0 + toReal a.c1_0 * toReal b.c0)) * z 0)
        ((toReal p.c1_1 - (toReal a.c0 * toReal b.c1_1 + toReal a.c1_1 * toReal b.c0)) * z 1)
        ((toReal p.c1_2 - (toReal a.c0 * toReal b.c1_2 + toReal a.c1_2 * toReal b.c0)) * z 2)
        ((toReal p.c1_3 - (toReal a.c0 * toReal b.c1_3 + toReal a.c1_3 * toReal b.c0)) * z 3)
        ((toReal p.c1_4 - (toReal a.c0 * toReal b.c1_4 + toReal a.c1_4 * toReal b.c0)) * z 4)
      have e0 := (abs_mul_le_of_le_one (hz 0)).trans (madd2_props a0 b1 a1 b0).2
      have e1 := (abs_mul_le_of_le_one (hz 1)).trans (madd2_props a0 b2 a2 b0).2
      have e2 := (abs_mul_le_of_le_one (hz 2)).trans (madd2_props a0 b3 a3 b0).2
      have e3 := (abs_mul_le_of_le_one (hz 3)).trans (madd2_props a0 b4 a4 b0).2
      have e4 := (abs_mul_le_of_le_one (hz 4)).trans (madd2_props a0 b5 a5 b0).2
      have hr10 : radReal 2 + radReal 2 + radReal 2 + radReal 2 + radReal 2 = radReal 10 := by
        simp only [← radReal_add]
      linarith only [hs5, e0, e1, e2, e3, e4, hr10]
    have hd2 : |p.eval2 z - (a.eval0 * b.eval2 z + a.eval1 z * b.eval1 z + a.eval2 z * b.eval0)| ≤
        radReal 55 := by
      have hid : p.eval2 z - (a.eval0 * b.eval2 z + a.eval1 z * b.eval1 z + a.eval2 z * b.eval0) =
          (toReal p.c2_00 - (toReal a.c0 * toReal b.c2_00 + toReal a.c2_00 * toReal b.c0 +
            toReal a.c1_0 * toReal b.c1_0)) * (z 0 * z 0) +
          (toReal p.c2_01 - (toReal a.c0 * toReal b.c2_01 + toReal a.c2_01 * toReal b.c0 +
            toReal a.c1_0 * toReal b.c1_1 + toReal a.c1_1 * toReal b.c1_0)) * (z 0 * z 1) +
          (toReal p.c2_02 - (toReal a.c0 * toReal b.c2_02 + toReal a.c2_02 * toReal b.c0 +
            toReal a.c1_0 * toReal b.c1_2 + toReal a.c1_2 * toReal b.c1_0)) * (z 0 * z 2) +
          (toReal p.c2_03 - (toReal a.c0 * toReal b.c2_03 + toReal a.c2_03 * toReal b.c0 +
            toReal a.c1_0 * toReal b.c1_3 + toReal a.c1_3 * toReal b.c1_0)) * (z 0 * z 3) +
          (toReal p.c2_04 - (toReal a.c0 * toReal b.c2_04 + toReal a.c2_04 * toReal b.c0 +
            toReal a.c1_0 * toReal b.c1_4 + toReal a.c1_4 * toReal b.c1_0)) * (z 0 * z 4) +
          (toReal p.c2_11 - (toReal a.c0 * toReal b.c2_11 + toReal a.c2_11 * toReal b.c0 +
            toReal a.c1_1 * toReal b.c1_1)) * (z 1 * z 1) +
          (toReal p.c2_12 - (toReal a.c0 * toReal b.c2_12 + toReal a.c2_12 * toReal b.c0 +
            toReal a.c1_1 * toReal b.c1_2 + toReal a.c1_2 * toReal b.c1_1)) * (z 1 * z 2) +
          (toReal p.c2_13 - (toReal a.c0 * toReal b.c2_13 + toReal a.c2_13 * toReal b.c0 +
            toReal a.c1_1 * toReal b.c1_3 + toReal a.c1_3 * toReal b.c1_1)) * (z 1 * z 3) +
          (toReal p.c2_14 - (toReal a.c0 * toReal b.c2_14 + toReal a.c2_14 * toReal b.c0 +
            toReal a.c1_1 * toReal b.c1_4 + toReal a.c1_4 * toReal b.c1_1)) * (z 1 * z 4) +
          (toReal p.c2_22 - (toReal a.c0 * toReal b.c2_22 + toReal a.c2_22 * toReal b.c0 +
            toReal a.c1_2 * toReal b.c1_2)) * (z 2 * z 2) +
          (toReal p.c2_23 - (toReal a.c0 * toReal b.c2_23 + toReal a.c2_23 * toReal b.c0 +
            toReal a.c1_2 * toReal b.c1_3 + toReal a.c1_3 * toReal b.c1_2)) * (z 2 * z 3) +
          (toReal p.c2_24 - (toReal a.c0 * toReal b.c2_24 + toReal a.c2_24 * toReal b.c0 +
            toReal a.c1_2 * toReal b.c1_4 + toReal a.c1_4 * toReal b.c1_2)) * (z 2 * z 4) +
          (toReal p.c2_33 - (toReal a.c0 * toReal b.c2_33 + toReal a.c2_33 * toReal b.c0 +
            toReal a.c1_3 * toReal b.c1_3)) * (z 3 * z 3) +
          (toReal p.c2_34 - (toReal a.c0 * toReal b.c2_34 + toReal a.c2_34 * toReal b.c0 +
            toReal a.c1_3 * toReal b.c1_4 + toReal a.c1_4 * toReal b.c1_3)) * (z 3 * z 4) +
          (toReal p.c2_44 - (toReal a.c0 * toReal b.c2_44 + toReal a.c2_44 * toReal b.c0 +
            toReal a.c1_4 * toReal b.c1_4)) * (z 4 * z 4) := by
        dsimp [TM2_5.eval0, TM2_5.eval1, TM2_5.eval2]; ring
      rw [hid]
      have hs15 := abs_sum15_le
        ((toReal p.c2_00 - (toReal a.c0 * toReal b.c2_00 + toReal a.c2_00 * toReal b.c0 +
          toReal a.c1_0 * toReal b.c1_0)) * (z 0 * z 0))
        ((toReal p.c2_01 - (toReal a.c0 * toReal b.c2_01 + toReal a.c2_01 * toReal b.c0 +
          toReal a.c1_0 * toReal b.c1_1 + toReal a.c1_1 * toReal b.c1_0)) * (z 0 * z 1))
        ((toReal p.c2_02 - (toReal a.c0 * toReal b.c2_02 + toReal a.c2_02 * toReal b.c0 +
          toReal a.c1_0 * toReal b.c1_2 + toReal a.c1_2 * toReal b.c1_0)) * (z 0 * z 2))
        ((toReal p.c2_03 - (toReal a.c0 * toReal b.c2_03 + toReal a.c2_03 * toReal b.c0 +
          toReal a.c1_0 * toReal b.c1_3 + toReal a.c1_3 * toReal b.c1_0)) * (z 0 * z 3))
        ((toReal p.c2_04 - (toReal a.c0 * toReal b.c2_04 + toReal a.c2_04 * toReal b.c0 +
          toReal a.c1_0 * toReal b.c1_4 + toReal a.c1_4 * toReal b.c1_0)) * (z 0 * z 4))
        ((toReal p.c2_11 - (toReal a.c0 * toReal b.c2_11 + toReal a.c2_11 * toReal b.c0 +
          toReal a.c1_1 * toReal b.c1_1)) * (z 1 * z 1))
        ((toReal p.c2_12 - (toReal a.c0 * toReal b.c2_12 + toReal a.c2_12 * toReal b.c0 +
          toReal a.c1_1 * toReal b.c1_2 + toReal a.c1_2 * toReal b.c1_1)) * (z 1 * z 2))
        ((toReal p.c2_13 - (toReal a.c0 * toReal b.c2_13 + toReal a.c2_13 * toReal b.c0 +
          toReal a.c1_1 * toReal b.c1_3 + toReal a.c1_3 * toReal b.c1_1)) * (z 1 * z 3))
        ((toReal p.c2_14 - (toReal a.c0 * toReal b.c2_14 + toReal a.c2_14 * toReal b.c0 +
          toReal a.c1_1 * toReal b.c1_4 + toReal a.c1_4 * toReal b.c1_1)) * (z 1 * z 4))
        ((toReal p.c2_22 - (toReal a.c0 * toReal b.c2_22 + toReal a.c2_22 * toReal b.c0 +
          toReal a.c1_2 * toReal b.c1_2)) * (z 2 * z 2))
        ((toReal p.c2_23 - (toReal a.c0 * toReal b.c2_23 + toReal a.c2_23 * toReal b.c0 +
          toReal a.c1_2 * toReal b.c1_3 + toReal a.c1_3 * toReal b.c1_2)) * (z 2 * z 3))
        ((toReal p.c2_24 - (toReal a.c0 * toReal b.c2_24 + toReal a.c2_24 * toReal b.c0 +
          toReal a.c1_2 * toReal b.c1_4 + toReal a.c1_4 * toReal b.c1_2)) * (z 2 * z 4))
        ((toReal p.c2_33 - (toReal a.c0 * toReal b.c2_33 + toReal a.c2_33 * toReal b.c0 +
          toReal a.c1_3 * toReal b.c1_3)) * (z 3 * z 3))
        ((toReal p.c2_34 - (toReal a.c0 * toReal b.c2_34 + toReal a.c2_34 * toReal b.c0 +
          toReal a.c1_3 * toReal b.c1_4 + toReal a.c1_4 * toReal b.c1_3)) * (z 3 * z 4))
        ((toReal p.c2_44 - (toReal a.c0 * toReal b.c2_44 + toReal a.c2_44 * toReal b.c0 +
          toReal a.c1_4 * toReal b.c1_4)) * (z 4 * z 4))
      have e00 := (abs_mul2_le_of_le_one (hz 0) (hz 0)).trans (madd3_props a0 b6 a6 b0 a1 b1).2
      have e01 := (abs_mul2_le_of_le_one (hz 0) (hz 1)).trans
        (madd4_props a0 b7 a7 b0 a1 b2 a2 b1).2
      have e02 := (abs_mul2_le_of_le_one (hz 0) (hz 2)).trans
        (madd4_props a0 b8 a8 b0 a1 b3 a3 b1).2
      have e03 := (abs_mul2_le_of_le_one (hz 0) (hz 3)).trans
        (madd4_props a0 b9 a9 b0 a1 b4 a4 b1).2
      have e04 := (abs_mul2_le_of_le_one (hz 0) (hz 4)).trans
        (madd4_props a0 b10 a10 b0 a1 b5 a5 b1).2
      have e11 := (abs_mul2_le_of_le_one (hz 1) (hz 1)).trans (madd3_props a0 b11 a11 b0 a2 b2).2
      have e12 := (abs_mul2_le_of_le_one (hz 1) (hz 2)).trans
        (madd4_props a0 b12 a12 b0 a2 b3 a3 b2).2
      have e13 := (abs_mul2_le_of_le_one (hz 1) (hz 3)).trans
        (madd4_props a0 b13 a13 b0 a2 b4 a4 b2).2
      have e14 := (abs_mul2_le_of_le_one (hz 1) (hz 4)).trans
        (madd4_props a0 b14 a14 b0 a2 b5 a5 b2).2
      have e22 := (abs_mul2_le_of_le_one (hz 2) (hz 2)).trans (madd3_props a0 b15 a15 b0 a3 b3).2
      have e23 := (abs_mul2_le_of_le_one (hz 2) (hz 3)).trans
        (madd4_props a0 b16 a16 b0 a3 b4 a4 b3).2
      have e24 := (abs_mul2_le_of_le_one (hz 2) (hz 4)).trans
        (madd4_props a0 b17 a17 b0 a3 b5 a5 b3).2
      have e33 := (abs_mul2_le_of_le_one (hz 3) (hz 3)).trans (madd3_props a0 b18 a18 b0 a4 b4).2
      have e34 := (abs_mul2_le_of_le_one (hz 3) (hz 4)).trans
        (madd4_props a0 b19 a19 b0 a4 b5 a5 b4).2
      have e44 := (abs_mul2_le_of_le_one (hz 4) (hz 4)).trans (madd3_props a0 b20 a20 b0 a5 b5).2
      have hr55 : radReal 3 + radReal 4 + radReal 4 + radReal 4 + radReal 4 +
          radReal 3 + radReal 4 + radReal 4 + radReal 4 + radReal 3 +
          radReal 4 + radReal 4 + radReal 3 + radReal 4 + radReal 3 = radReal 55 := by
        simp only [← radReal_add]
      linarith only [hs15, e00, e01, e02, e03, e04, e11, e12, e13, e14, e22, e23, e24,
        e33, e34, e44, hr55]
    -- High-degree polynomial tail (deg 3 + deg 4) and remainder cross-terms:
    have ht1 : |a.eval1 z * b.eval2 z| ≤ radReal (rmulHi a.mag1 b.mag2) := by
      rw [abs_mul]
      exact (mul_le_mul (a.eval1_abs_le hz) (b.eval2_abs_le hz) (abs_nonneg _)
        (radReal_nonneg _)).trans (le_rmulHi a.mag1 b.mag2)
    have ht2 : |a.eval2 z * b.eval1 z| ≤ radReal (rmulHi a.mag2 b.mag1) := by
      rw [abs_mul]
      exact (mul_le_mul (a.eval2_abs_le hz) (b.eval1_abs_le hz) (abs_nonneg _)
        (radReal_nonneg _)).trans (le_rmulHi a.mag2 b.mag1)
    have ht3 : |a.eval2 z * b.eval2 z| ≤ radReal (rmulHi a.mag2 b.mag2) := by
      rw [abs_mul]
      exact (mul_le_mul (a.eval2_abs_le hz) (b.eval2_abs_le hz) (abs_nonneg _)
        (radReal_nonneg _)).trans (le_rmulHi a.mag2 b.mag2)
    have hre1 : |a.evalPoly z * (g z - b.evalPoly z)| ≤
        radReal (rmulHi (a.mag0 + a.mag1 + a.mag2) b.rad) := by
      rw [abs_mul]
      exact (mul_le_mul (a.evalPoly_abs_le hz) (hrb z hz) (abs_nonneg _)
        (radReal_nonneg _)).trans (le_rmulHi _ _)
    have hre2 : |b.evalPoly z * (f z - a.evalPoly z)| ≤
        radReal (rmulHi (b.mag0 + b.mag1 + b.mag2) a.rad) := by
      rw [abs_mul]
      exact (mul_le_mul (b.evalPoly_abs_le hz) (hra z hz) (abs_nonneg _)
        (radReal_nonneg _)).trans (le_rmulHi _ _)
    have hre3 : |(f z - a.evalPoly z) * (g z - b.evalPoly z)| ≤ radReal (rmulHi a.rad b.rad) := by
      rw [abs_mul]
      exact (mul_le_mul (hra z hz) (hrb z hz) (abs_nonneg _)
        (radReal_nonneg _)).trans (le_rmulHi _ _)
    have hmaster : f z * g z - p.evalPoly z =
        -(p.eval0 - a.eval0 * b.eval0) -
        (p.eval1 z - (a.eval0 * b.eval1 z + a.eval1 z * b.eval0)) -
        (p.eval2 z - (a.eval0 * b.eval2 z + a.eval1 z * b.eval1 z + a.eval2 z * b.eval0)) +
        a.eval1 z * b.eval2 z + a.eval2 z * b.eval1 z + a.eval2 z * b.eval2 z +
        a.evalPoly z * (g z - b.evalPoly z) + b.evalPoly z * (f z - a.evalPoly z) +
        (f z - a.evalPoly z) * (g z - b.evalPoly z) := by
      dsimp [TM2_5.evalPoly]; ring
    change |f z * g z - p.evalPoly z| ≤ radReal (tail + rem + 66)
    rw [hmaster]
    dsimp only [tail, rem]
    simp only [radReal_add]
    have h66 : radReal 1 + radReal 10 + radReal 55 = radReal 66 := by simp only [← radReal_add]
    have htri : |-(p.eval0 - a.eval0 * b.eval0) -
        (p.eval1 z - (a.eval0 * b.eval1 z + a.eval1 z * b.eval0)) -
        (p.eval2 z - (a.eval0 * b.eval2 z + a.eval1 z * b.eval1 z + a.eval2 z * b.eval0)) +
        a.eval1 z * b.eval2 z + a.eval2 z * b.eval1 z + a.eval2 z * b.eval2 z +
        a.evalPoly z * (g z - b.evalPoly z) + b.evalPoly z * (f z - a.evalPoly z) +
        (f z - a.evalPoly z) * (g z - b.evalPoly z)| ≤
        |p.eval0 - a.eval0 * b.eval0| +
        |p.eval1 z - (a.eval0 * b.eval1 z + a.eval1 z * b.eval0)| +
        |p.eval2 z - (a.eval0 * b.eval2 z + a.eval1 z * b.eval1 z + a.eval2 z * b.eval0)| +
        |a.eval1 z * b.eval2 z| + |a.eval2 z * b.eval1 z| + |a.eval2 z * b.eval2 z| +
        |a.evalPoly z * (g z - b.evalPoly z)| + |b.evalPoly z * (f z - a.evalPoly z)| +
        |(f z - a.evalPoly z) * (g z - b.evalPoly z)| := by
      have s1 := abs_add_le
        (-(p.eval0 - a.eval0 * b.eval0) -
          (p.eval1 z - (a.eval0 * b.eval1 z + a.eval1 z * b.eval0)) -
          (p.eval2 z - (a.eval0 * b.eval2 z + a.eval1 z * b.eval1 z + a.eval2 z * b.eval0)) +
          a.eval1 z * b.eval2 z + a.eval2 z * b.eval1 z + a.eval2 z * b.eval2 z +
          a.evalPoly z * (g z - b.evalPoly z) + b.evalPoly z * (f z - a.evalPoly z))
        ((f z - a.evalPoly z) * (g z - b.evalPoly z))
      have s2 := abs_add_le
        (-(p.eval0 - a.eval0 * b.eval0) -
          (p.eval1 z - (a.eval0 * b.eval1 z + a.eval1 z * b.eval0)) -
          (p.eval2 z - (a.eval0 * b.eval2 z + a.eval1 z * b.eval1 z + a.eval2 z * b.eval0)) +
          a.eval1 z * b.eval2 z + a.eval2 z * b.eval1 z + a.eval2 z * b.eval2 z +
          a.evalPoly z * (g z - b.evalPoly z))
        (b.evalPoly z * (f z - a.evalPoly z))
      have s3 := abs_add_le
        (-(p.eval0 - a.eval0 * b.eval0) -
          (p.eval1 z - (a.eval0 * b.eval1 z + a.eval1 z * b.eval0)) -
          (p.eval2 z - (a.eval0 * b.eval2 z + a.eval1 z * b.eval1 z + a.eval2 z * b.eval0)) +
          a.eval1 z * b.eval2 z + a.eval2 z * b.eval1 z + a.eval2 z * b.eval2 z)
        (a.evalPoly z * (g z - b.evalPoly z))
      have s4 := abs_add_le
        (-(p.eval0 - a.eval0 * b.eval0) -
          (p.eval1 z - (a.eval0 * b.eval1 z + a.eval1 z * b.eval0)) -
          (p.eval2 z - (a.eval0 * b.eval2 z + a.eval1 z * b.eval1 z + a.eval2 z * b.eval0)) +
          a.eval1 z * b.eval2 z + a.eval2 z * b.eval1 z)
        (a.eval2 z * b.eval2 z)
      have s5 := abs_add_le
        (-(p.eval0 - a.eval0 * b.eval0) -
          (p.eval1 z - (a.eval0 * b.eval1 z + a.eval1 z * b.eval0)) -
          (p.eval2 z - (a.eval0 * b.eval2 z + a.eval1 z * b.eval1 z + a.eval2 z * b.eval0)) +
          a.eval1 z * b.eval2 z)
        (a.eval2 z * b.eval1 z)
      have s6 := abs_add_le
        (-(p.eval0 - a.eval0 * b.eval0) -
          (p.eval1 z - (a.eval0 * b.eval1 z + a.eval1 z * b.eval0)) -
          (p.eval2 z - (a.eval0 * b.eval2 z + a.eval1 z * b.eval1 z + a.eval2 z * b.eval0)))
        (a.eval1 z * b.eval2 z)
      have s7 := abs_sub
        (-(p.eval0 - a.eval0 * b.eval0) -
          (p.eval1 z - (a.eval0 * b.eval1 z + a.eval1 z * b.eval0)))
        (p.eval2 z - (a.eval0 * b.eval2 z + a.eval1 z * b.eval1 z + a.eval2 z * b.eval0))
      have s8 := abs_sub (-(p.eval0 - a.eval0 * b.eval0))
        (p.eval1 z - (a.eval0 * b.eval1 z + a.eval1 z * b.eval0))
      rw [abs_neg] at s8
      linarith only [s1, s2, s3, s4, s5, s6, s7, s8]
    linarith only [htri, hd0, hd1, hd2, ht1, ht2, ht3, hre1, hre2, hre3, h66]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    exact TM2_5.top_sound _

lemma TM2_5.sq_sound {a : TM2_5} {f : (Fin 5 → ℝ) → ℝ} (ha : a.Mem f) :
    a.sq.Mem (fun z => f z ^ 2) := by
  unfold TM2_5.sq
  by_cases h1 : a.ok = true
  · simp only [h1, ↓reduceIte]
    apply TM2_5.withCheck_mem
    intro _ _ z hz
    rcases ha h1 with ⟨ra, hra⟩
    rcases TM2_5.allInRange_unpack ra with
      ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
       a15, a16, a17, a18, a19, a20⟩
    set tail := 2 * rmulHi a.mag1 a.mag2 + rmulHi a.mag2 a.mag2
    set rem := 2 * rmulHi (a.mag0 + a.mag1 + a.mag2) a.rad + rmulHi a.rad a.rad
    set p : TM2_5 :=
      ⟨nmul a.c0 a.c0,
       smul2 a.c0 a.c1_0, smul2 a.c0 a.c1_1, smul2 a.c0 a.c1_2,
       smul2 a.c0 a.c1_3, smul2 a.c0 a.c1_4,
       nadd (smul2 a.c0 a.c2_00) (nmul a.c1_0 a.c1_0),
       nadd (smul2 a.c0 a.c2_01) (smul2 a.c1_0 a.c1_1),
       nadd (smul2 a.c0 a.c2_02) (smul2 a.c1_0 a.c1_2),
       nadd (smul2 a.c0 a.c2_03) (smul2 a.c1_0 a.c1_3),
       nadd (smul2 a.c0 a.c2_04) (smul2 a.c1_0 a.c1_4),
       nadd (smul2 a.c0 a.c2_11) (nmul a.c1_1 a.c1_1),
       nadd (smul2 a.c0 a.c2_12) (smul2 a.c1_1 a.c1_2),
       nadd (smul2 a.c0 a.c2_13) (smul2 a.c1_1 a.c1_3),
       nadd (smul2 a.c0 a.c2_14) (smul2 a.c1_1 a.c1_4),
       nadd (smul2 a.c0 a.c2_22) (nmul a.c1_2 a.c1_2),
       nadd (smul2 a.c0 a.c2_23) (smul2 a.c1_2 a.c1_3),
       nadd (smul2 a.c0 a.c2_24) (smul2 a.c1_2 a.c1_4),
       nadd (smul2 a.c0 a.c2_33) (nmul a.c1_3 a.c1_3),
       nadd (smul2 a.c0 a.c2_34) (smul2 a.c1_3 a.c1_4),
       nadd (smul2 a.c0 a.c2_44) (nmul a.c1_4 a.c1_4),
       tail + rem + 66, true⟩
    have hd0 : |p.eval0 - a.eval0 * a.eval0| ≤ radReal 1 := (nmul_props a0 a0).2
    have hd1 : |p.eval1 z - (2 * (a.eval0 * a.eval1 z))| ≤ radReal 10 := by
      have hid : p.eval1 z - 2 * (a.eval0 * a.eval1 z) =
          (toReal p.c1_0 - 2 * (toReal a.c0 * toReal a.c1_0)) * z 0 +
          (toReal p.c1_1 - 2 * (toReal a.c0 * toReal a.c1_1)) * z 1 +
          (toReal p.c1_2 - 2 * (toReal a.c0 * toReal a.c1_2)) * z 2 +
          (toReal p.c1_3 - 2 * (toReal a.c0 * toReal a.c1_3)) * z 3 +
          (toReal p.c1_4 - 2 * (toReal a.c0 * toReal a.c1_4)) * z 4 := by
        dsimp [TM2_5.eval0, TM2_5.eval1]; ring
      rw [hid]
      have hs5 := abs_sum5_le
        ((toReal p.c1_0 - 2 * (toReal a.c0 * toReal a.c1_0)) * z 0)
        ((toReal p.c1_1 - 2 * (toReal a.c0 * toReal a.c1_1)) * z 1)
        ((toReal p.c1_2 - 2 * (toReal a.c0 * toReal a.c1_2)) * z 2)
        ((toReal p.c1_3 - 2 * (toReal a.c0 * toReal a.c1_3)) * z 3)
        ((toReal p.c1_4 - 2 * (toReal a.c0 * toReal a.c1_4)) * z 4)
      have e0 := (abs_mul_le_of_le_one (hz 0)).trans (smul2_props a0 a1).2
      have e1 := (abs_mul_le_of_le_one (hz 1)).trans (smul2_props a0 a2).2
      have e2 := (abs_mul_le_of_le_one (hz 2)).trans (smul2_props a0 a3).2
      have e3 := (abs_mul_le_of_le_one (hz 3)).trans (smul2_props a0 a4).2
      have e4 := (abs_mul_le_of_le_one (hz 4)).trans (smul2_props a0 a5).2
      have hr10 : radReal 2 + radReal 2 + radReal 2 + radReal 2 + radReal 2 = radReal 10 := by
        simp only [← radReal_add]
      linarith only [hs5, e0, e1, e2, e3, e4, hr10]
    have hd2 : |p.eval2 z - (2 * (a.eval0 * a.eval2 z) + a.eval1 z * a.eval1 z)| ≤ radReal 55 := by
      have hid : p.eval2 z - (2 * (a.eval0 * a.eval2 z) + a.eval1 z * a.eval1 z) =
          (toReal p.c2_00 - (2 * (toReal a.c0 * toReal a.c2_00) +
            toReal a.c1_0 * toReal a.c1_0)) * (z 0 * z 0) +
          (toReal p.c2_01 - (2 * (toReal a.c0 * toReal a.c2_01) +
            2 * (toReal a.c1_0 * toReal a.c1_1))) * (z 0 * z 1) +
          (toReal p.c2_02 - (2 * (toReal a.c0 * toReal a.c2_02) +
            2 * (toReal a.c1_0 * toReal a.c1_2))) * (z 0 * z 2) +
          (toReal p.c2_03 - (2 * (toReal a.c0 * toReal a.c2_03) +
            2 * (toReal a.c1_0 * toReal a.c1_3))) * (z 0 * z 3) +
          (toReal p.c2_04 - (2 * (toReal a.c0 * toReal a.c2_04) +
            2 * (toReal a.c1_0 * toReal a.c1_4))) * (z 0 * z 4) +
          (toReal p.c2_11 - (2 * (toReal a.c0 * toReal a.c2_11) +
            toReal a.c1_1 * toReal a.c1_1)) * (z 1 * z 1) +
          (toReal p.c2_12 - (2 * (toReal a.c0 * toReal a.c2_12) +
            2 * (toReal a.c1_1 * toReal a.c1_2))) * (z 1 * z 2) +
          (toReal p.c2_13 - (2 * (toReal a.c0 * toReal a.c2_13) +
            2 * (toReal a.c1_1 * toReal a.c1_3))) * (z 1 * z 3) +
          (toReal p.c2_14 - (2 * (toReal a.c0 * toReal a.c2_14) +
            2 * (toReal a.c1_1 * toReal a.c1_4))) * (z 1 * z 4) +
          (toReal p.c2_22 - (2 * (toReal a.c0 * toReal a.c2_22) +
            toReal a.c1_2 * toReal a.c1_2)) * (z 2 * z 2) +
          (toReal p.c2_23 - (2 * (toReal a.c0 * toReal a.c2_23) +
            2 * (toReal a.c1_2 * toReal a.c1_3))) * (z 2 * z 3) +
          (toReal p.c2_24 - (2 * (toReal a.c0 * toReal a.c2_24) +
            2 * (toReal a.c1_2 * toReal a.c1_4))) * (z 2 * z 4) +
          (toReal p.c2_33 - (2 * (toReal a.c0 * toReal a.c2_33) +
            toReal a.c1_3 * toReal a.c1_3)) * (z 3 * z 3) +
          (toReal p.c2_34 - (2 * (toReal a.c0 * toReal a.c2_34) +
            2 * (toReal a.c1_3 * toReal a.c1_4))) * (z 3 * z 4) +
          (toReal p.c2_44 - (2 * (toReal a.c0 * toReal a.c2_44) +
            toReal a.c1_4 * toReal a.c1_4)) * (z 4 * z 4) := by
        dsimp [TM2_5.eval0, TM2_5.eval1, TM2_5.eval2]; ring
      rw [hid]
      have hs15 := abs_sum15_le
        ((toReal p.c2_00 - (2 * (toReal a.c0 * toReal a.c2_00) +
          toReal a.c1_0 * toReal a.c1_0)) * (z 0 * z 0))
        ((toReal p.c2_01 - (2 * (toReal a.c0 * toReal a.c2_01) +
          2 * (toReal a.c1_0 * toReal a.c1_1))) * (z 0 * z 1))
        ((toReal p.c2_02 - (2 * (toReal a.c0 * toReal a.c2_02) +
          2 * (toReal a.c1_0 * toReal a.c1_2))) * (z 0 * z 2))
        ((toReal p.c2_03 - (2 * (toReal a.c0 * toReal a.c2_03) +
          2 * (toReal a.c1_0 * toReal a.c1_3))) * (z 0 * z 3))
        ((toReal p.c2_04 - (2 * (toReal a.c0 * toReal a.c2_04) +
          2 * (toReal a.c1_0 * toReal a.c1_4))) * (z 0 * z 4))
        ((toReal p.c2_11 - (2 * (toReal a.c0 * toReal a.c2_11) +
          toReal a.c1_1 * toReal a.c1_1)) * (z 1 * z 1))
        ((toReal p.c2_12 - (2 * (toReal a.c0 * toReal a.c2_12) +
          2 * (toReal a.c1_1 * toReal a.c1_2))) * (z 1 * z 2))
        ((toReal p.c2_13 - (2 * (toReal a.c0 * toReal a.c2_13) +
          2 * (toReal a.c1_1 * toReal a.c1_3))) * (z 1 * z 3))
        ((toReal p.c2_14 - (2 * (toReal a.c0 * toReal a.c2_14) +
          2 * (toReal a.c1_1 * toReal a.c1_4))) * (z 1 * z 4))
        ((toReal p.c2_22 - (2 * (toReal a.c0 * toReal a.c2_22) +
          toReal a.c1_2 * toReal a.c1_2)) * (z 2 * z 2))
        ((toReal p.c2_23 - (2 * (toReal a.c0 * toReal a.c2_23) +
          2 * (toReal a.c1_2 * toReal a.c1_3))) * (z 2 * z 3))
        ((toReal p.c2_24 - (2 * (toReal a.c0 * toReal a.c2_24) +
          2 * (toReal a.c1_2 * toReal a.c1_4))) * (z 2 * z 4))
        ((toReal p.c2_33 - (2 * (toReal a.c0 * toReal a.c2_33) +
          toReal a.c1_3 * toReal a.c1_3)) * (z 3 * z 3))
        ((toReal p.c2_34 - (2 * (toReal a.c0 * toReal a.c2_34) +
          2 * (toReal a.c1_3 * toReal a.c1_4))) * (z 3 * z 4))
        ((toReal p.c2_44 - (2 * (toReal a.c0 * toReal a.c2_44) +
          toReal a.c1_4 * toReal a.c1_4)) * (z 4 * z 4))
      have e00 := (abs_mul2_le_of_le_one (hz 0) (hz 0)).trans (sq_diag_props a0 a6 a1)
      have e01 := (abs_mul2_le_of_le_one (hz 0) (hz 1)).trans (sq_off_props a0 a7 a1 a2)
      have e02 := (abs_mul2_le_of_le_one (hz 0) (hz 2)).trans (sq_off_props a0 a8 a1 a3)
      have e03 := (abs_mul2_le_of_le_one (hz 0) (hz 3)).trans (sq_off_props a0 a9 a1 a4)
      have e04 := (abs_mul2_le_of_le_one (hz 0) (hz 4)).trans (sq_off_props a0 a10 a1 a5)
      have e11 := (abs_mul2_le_of_le_one (hz 1) (hz 1)).trans (sq_diag_props a0 a11 a2)
      have e12 := (abs_mul2_le_of_le_one (hz 1) (hz 2)).trans (sq_off_props a0 a12 a2 a3)
      have e13 := (abs_mul2_le_of_le_one (hz 1) (hz 3)).trans (sq_off_props a0 a13 a2 a4)
      have e14 := (abs_mul2_le_of_le_one (hz 1) (hz 4)).trans (sq_off_props a0 a14 a2 a5)
      have e22 := (abs_mul2_le_of_le_one (hz 2) (hz 2)).trans (sq_diag_props a0 a15 a3)
      have e23 := (abs_mul2_le_of_le_one (hz 2) (hz 3)).trans (sq_off_props a0 a16 a3 a4)
      have e24 := (abs_mul2_le_of_le_one (hz 2) (hz 4)).trans (sq_off_props a0 a17 a3 a5)
      have e33 := (abs_mul2_le_of_le_one (hz 3) (hz 3)).trans (sq_diag_props a0 a18 a4)
      have e34 := (abs_mul2_le_of_le_one (hz 3) (hz 4)).trans (sq_off_props a0 a19 a4 a5)
      have e44 := (abs_mul2_le_of_le_one (hz 4) (hz 4)).trans (sq_diag_props a0 a20 a5)
      have hr55 : radReal 3 + radReal 4 + radReal 4 + radReal 4 + radReal 4 +
          radReal 3 + radReal 4 + radReal 4 + radReal 4 + radReal 3 +
          radReal 4 + radReal 4 + radReal 3 + radReal 4 + radReal 3 = radReal 55 := by
        simp only [← radReal_add]
      linarith only [hs15, e00, e01, e02, e03, e04, e11, e12, e13, e14, e22, e23, e24,
        e33, e34, e44, hr55]
    have ht1 : |2 * (a.eval1 z * a.eval2 z)| ≤ 2 * radReal (rmulHi a.mag1 a.mag2) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul]
      have h12 := (mul_le_mul (a.eval1_abs_le hz) (a.eval2_abs_le hz) (abs_nonneg _)
        (radReal_nonneg _)).trans (le_rmulHi a.mag1 a.mag2)
      linarith only [h12]
    have ht2 : |a.eval2 z * a.eval2 z| ≤ radReal (rmulHi a.mag2 a.mag2) := by
      rw [abs_mul]
      exact (mul_le_mul (a.eval2_abs_le hz) (a.eval2_abs_le hz) (abs_nonneg _)
        (radReal_nonneg _)).trans (le_rmulHi a.mag2 a.mag2)
    have hre1 : |2 * (a.evalPoly z * (f z - a.evalPoly z))| ≤
        2 * radReal (rmulHi (a.mag0 + a.mag1 + a.mag2) a.rad) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul]
      have h := (mul_le_mul (a.evalPoly_abs_le hz) (hra z hz) (abs_nonneg _)
        (radReal_nonneg _)).trans (le_rmulHi _ _)
      linarith only [h]
    have hre2 : |(f z - a.evalPoly z) * (f z - a.evalPoly z)| ≤ radReal (rmulHi a.rad a.rad) := by
      rw [abs_mul]
      exact (mul_le_mul (hra z hz) (hra z hz) (abs_nonneg _)
        (radReal_nonneg _)).trans (le_rmulHi _ _)
    have hmaster : f z ^ 2 - p.evalPoly z =
        -(p.eval0 - a.eval0 * a.eval0) -
        (p.eval1 z - 2 * (a.eval0 * a.eval1 z)) -
        (p.eval2 z - (2 * (a.eval0 * a.eval2 z) + a.eval1 z * a.eval1 z)) +
        2 * (a.eval1 z * a.eval2 z) + a.eval2 z * a.eval2 z +
        2 * (a.evalPoly z * (f z - a.evalPoly z)) +
        (f z - a.evalPoly z) * (f z - a.evalPoly z) := by
      dsimp [TM2_5.evalPoly]; ring
    change |f z ^ 2 - p.evalPoly z| ≤ radReal (tail + rem + 66)
    rw [hmaster]
    dsimp only [tail, rem]
    have h2r (n : Nat) : radReal (2 * n) = 2 * radReal n := by
      unfold radReal; push_cast; ring
    simp only [radReal_add, h2r]
    have h66 : radReal 1 + radReal 10 + radReal 55 = radReal 66 := by simp only [← radReal_add]
    have s1 := abs_add_le
      (-(p.eval0 - a.eval0 * a.eval0) - (p.eval1 z - 2 * (a.eval0 * a.eval1 z)) -
        (p.eval2 z - (2 * (a.eval0 * a.eval2 z) + a.eval1 z * a.eval1 z)) +
        2 * (a.eval1 z * a.eval2 z) + a.eval2 z * a.eval2 z +
        2 * (a.evalPoly z * (f z - a.evalPoly z)))
      ((f z - a.evalPoly z) * (f z - a.evalPoly z))
    have s2 := abs_add_le
      (-(p.eval0 - a.eval0 * a.eval0) - (p.eval1 z - 2 * (a.eval0 * a.eval1 z)) -
        (p.eval2 z - (2 * (a.eval0 * a.eval2 z) + a.eval1 z * a.eval1 z)) +
        2 * (a.eval1 z * a.eval2 z) + a.eval2 z * a.eval2 z)
      (2 * (a.evalPoly z * (f z - a.evalPoly z)))
    have s3 := abs_add_le
      (-(p.eval0 - a.eval0 * a.eval0) - (p.eval1 z - 2 * (a.eval0 * a.eval1 z)) -
        (p.eval2 z - (2 * (a.eval0 * a.eval2 z) + a.eval1 z * a.eval1 z)) +
        2 * (a.eval1 z * a.eval2 z))
      (a.eval2 z * a.eval2 z)
    have s4 := abs_add_le
      (-(p.eval0 - a.eval0 * a.eval0) - (p.eval1 z - 2 * (a.eval0 * a.eval1 z)) -
        (p.eval2 z - (2 * (a.eval0 * a.eval2 z) + a.eval1 z * a.eval1 z)))
      (2 * (a.eval1 z * a.eval2 z))
    have s5 := abs_sub
      (-(p.eval0 - a.eval0 * a.eval0) - (p.eval1 z - 2 * (a.eval0 * a.eval1 z)))
      (p.eval2 z - (2 * (a.eval0 * a.eval2 z) + a.eval1 z * a.eval1 z))
    have s6 := abs_sub (-(p.eval0 - a.eval0 * a.eval0)) (p.eval1 z - 2 * (a.eval0 * a.eval1 z))
    rw [abs_neg] at s6
    linarith only [s1, s2, s3, s4, s5, s6, hd0, hd1, hd2, ht1, ht2, hre1, hre2, h66]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    exact TM2_5.top_sound _

theorem TM2_5.compT2_sound {t : TM2_5} {f : (Fin 5 → ℝ) → ℝ} {φ : ℝ → ℝ}
    {m : Nat} {c0 c1 c2 rem : MIv} {g0 g1 g2 : ℝ}
    (ht : t.Mem f) (hc0 : c0.Mem g0) (hc1 : c1.Mem g1) (hc2 : c2.Mem g2)
    (hrem : ∀ z : Fin 5 → ℝ, (∀ i, |z i| ≤ 1) →
      rem.Mem (φ (f z) - (g0 + g1 * (f z - toReal m) + g2 * (f z - toReal m) ^ 2))) :
    (t.compT2 m c0 c1 c2 rem).Mem (fun z => φ (f z)) := by
  have hd : (t.sub (TM2_5.const m)).Mem (fun z => f z - toReal m) :=
    TM2_5.sub_sound ht (TM2_5.const_sound m)
  have hd2 : (t.sub (TM2_5.const m)).sq.Mem (fun z => (f z - toReal m) ^ 2) :=
    TM2_5.sq_sound hd
  have hp0 : (TM2_5.fromIv c0).Mem (fun _ => g0) := TM2_5.fromIv_sound (fun _ _ => hc0)
  have hp1 : ((TM2_5.fromIv c1).mul (t.sub (TM2_5.const m))).Mem
      (fun z => g1 * (f z - toReal m)) :=
    TM2_5.mul_sound (TM2_5.fromIv_sound (fun _ _ => hc1)) hd
  have hp2 : ((TM2_5.fromIv c2).mul (t.sub (TM2_5.const m)).sq).Mem
      (fun z => g2 * (f z - toReal m) ^ 2) :=
    TM2_5.mul_sound (TM2_5.fromIv_sound (fun _ _ => hc2)) hd2
  have hpr : (TM2_5.fromIv rem).Mem
      (fun z => φ (f z) - (g0 + g1 * (f z - toReal m) + g2 * (f z - toReal m) ^ 2)) :=
    TM2_5.fromIv_sound hrem
  have hall := TM2_5.add_sound (TM2_5.add_sound (TM2_5.add_sound hp0 hp1) hp2) hpr
  have hfun : (fun z => g0 + g1 * (f z - toReal m) + g2 * (f z - toReal m) ^ 2 +
      (φ (f z) - (g0 + g1 * (f z - toReal m) + g2 * (f z - toReal m) ^ 2))) =
      fun z => φ (f z) := by
    funext z; ring
  simpa only [TM2_5.compT2, hfun] using hall

private lemma invT2Iv_sound {im1 im2 im3 mIv xIv : MIv} {m x : ℝ}
    (hm1 : im1.Mem m⁻¹) (hm2 : im2.Mem (m⁻¹ ^ 2)) (hm3 : im3.Mem (m⁻¹ ^ 3))
    (hm : mIv.Mem m) (hx : xIv.Mem x) :
    (invT2Iv im1 im2 im3 mIv xIv).Mem (Protect4.invT2 m x) := by
  have heq : Protect4.invT2 m x = m⁻¹ - (x - m) * m⁻¹ ^ 2 + (x - m) ^ 2 * m⁻¹ ^ 3 := by
    unfold Protect4.invT2; ring
  rw [heq]
  exact MIv.add_sound (MIv.sub_sound hm1 (MIv.mul_sound (MIv.sub_sound hx hm) hm2))
    (MIv.mul_sound (MIv.sq_sound (MIv.sub_sound hx hm)) hm3)

theorem TM2_5.inv_sound {t : TM2_5} {f : (Fin 5 → ℝ) → ℝ} (ht : t.Mem f) :
    t.inv.Mem (fun z => (f z)⁻¹) := by
  intro hok
  unfold TM2_5.inv at hok ⊢
  set I := t.bound
  by_cases h1 : (t.ok && I.ok && (BIAS + 1).ble I.lo && I.lo.ble t.c0 && t.c0.ble I.hi) = true
  · simp only [h1, ↓reduceIte] at hok ⊢
    simp only [Bool.and_eq_true, Nat.ble_eq] at h1
    rcases h1 with ⟨⟨⟨⟨_, hIok⟩, hlo_pos⟩, hlo_c0⟩, hc0_hi⟩
    set mIv := MIv.const t.c0; set aIv := MIv.const I.lo; set bIv := MIv.const I.hi
    set im1 := mIv.inv; set im2 := im1.sq; set im3 := im2.mul im1
    set ra := aIv.inv.sub (invT2Iv im1 im2 im3 mIv aIv)
    set rb := bIv.inv.sub (invT2Iv im1 im2 im3 mIv bIv)
    set rem := rb.join ra
    set m := toReal t.c0; set a := toReal I.lo; set b := toReal I.hi
    have ha_pos : 0 < a := by
      have : toReal ZERO < toReal I.lo := toReal_lt_toReal (by change BIAS < I.lo; omega)
      rwa [toReal_zero] at this
    have ham : a ≤ m := toReal_mono hlo_c0
    have hmb : m ≤ b := toReal_mono hc0_hi
    have hm_Iv : mIv.Mem m := MIv.const_sound t.c0
    have ha_Iv : aIv.Mem a := MIv.const_sound I.lo
    have hb_Iv : bIv.Mem b := MIv.const_sound I.hi
    have him1 : im1.Mem m⁻¹ := MIv.inv_sound hm_Iv
    have him2 : im2.Mem (m⁻¹ ^ 2) := MIv.sq_sound him1
    have him3 : im3.Mem (m⁻¹ ^ 3) := by
      have h := MIv.mul_sound him2 him1
      have heq : m⁻¹ ^ 2 * m⁻¹ = m⁻¹ ^ 3 := by ring
      rwa [heq] at h
    have hra : ra.Mem (a⁻¹ - Protect4.invT2 m a) :=
      MIv.sub_sound (MIv.inv_sound ha_Iv) (invT2Iv_sound him1 him2 him3 hm_Iv ha_Iv)
    have hrb : rb.Mem (b⁻¹ - Protect4.invT2 m b) :=
      MIv.sub_sound (MIv.inv_sound hb_Iv) (invT2Iv_sound him1 him2 him3 hm_Iv hb_Iv)
    have hcomp := TM2_5.compT2_sound (φ := fun x => x⁻¹) (m := t.c0) (rem := rem)
      (g0 := m⁻¹) (g1 := -(m⁻¹ ^ 2)) (g2 := m⁻¹ ^ 3)
      ht him1 (MIv.neg_sound him2) him3 ?_
    · exact hcomp hok
    · intro z hz
      rcases t.bound_sound ht hz hIok with ⟨_, _, hat, htb⟩
      have hbd := Protect4.inv_sub_invT2_bounds ha_pos ham hmb hat htb
      have hteq : m⁻¹ + -(m⁻¹ ^ 2) * (f z - m) + m⁻¹ ^ 3 * (f z - m) ^ 2 =
          Protect4.invT2 m (f z) := by
        unfold Protect4.invT2; ring
      rw [hteq]
      exact MIv.join_sound_between hrb hra hbd.1 hbd.2
  · simp [h1, TM2_5.top] at hok

private lemma invCubeT2Iv_sound {c0 c1 c2 mIv xIv : MIv} {m x : ℝ}
    (h0 : c0.Mem (m⁻¹ ^ 3)) (h1 : c1.Mem (-(3 * m⁻¹ ^ 4))) (h2 : c2.Mem (6 * m⁻¹ ^ 5))
    (hm : mIv.Mem m) (hx : xIv.Mem x) :
    (invCubeT2Iv c0 c1 c2 mIv xIv).Mem (Protect4.invCubeT2 m x) := by
  have heq : Protect4.invCubeT2 m x =
      m⁻¹ ^ 3 + -(3 * m⁻¹ ^ 4) * (x - m) + (6 * m⁻¹ ^ 5) * (x - m) ^ 2 := by
    unfold Protect4.invCubeT2; ring
  rw [heq]
  exact MIv.add_sound (MIv.add_sound h0 (MIv.mul_sound h1 (MIv.sub_sound hx hm)))
    (MIv.mul_sound h2 (MIv.sq_sound (MIv.sub_sound hx hm)))

theorem TM2_5.invCube_sound {t : TM2_5} {f : (Fin 5 → ℝ) → ℝ} (ht : t.Mem f) :
    t.invCube.Mem (fun z => (f z)⁻¹ ^ 3) := by
  intro hok
  unfold TM2_5.invCube at hok ⊢
  set I := t.bound
  by_cases h1 : (t.ok && I.ok && (BIAS + 1).ble I.lo && I.lo.ble t.c0 && t.c0.ble I.hi) = true
  · simp only [h1, ↓reduceIte] at hok ⊢
    simp only [Bool.and_eq_true, Nat.ble_eq] at h1
    rcases h1 with ⟨⟨⟨⟨_, hIok⟩, hlo_pos⟩, hlo_c0⟩, hc0_hi⟩
    set mIv := MIv.const t.c0; set aIv := MIv.const I.lo; set bIv := MIv.const I.hi
    set im1 := mIv.inv; set im3 := mIv.invCube; set im4 := im3.mul im1; set im5 := im4.mul im1
    set k3 := MIv.const (BIAS + 3 * SCALE); set k6 := MIv.const (BIAS + 6 * SCALE)
    set c1 := (k3.mul im4).neg; set c2 := k6.mul im5
    set ra := aIv.invCube.sub (invCubeT2Iv im3 c1 c2 mIv aIv)
    set rb := bIv.invCube.sub (invCubeT2Iv im3 c1 c2 mIv bIv)
    set rem := rb.join ra
    set m := toReal t.c0; set a := toReal I.lo; set b := toReal I.hi
    have ha_pos : 0 < a := by
      have : toReal ZERO < toReal I.lo := toReal_lt_toReal (by change BIAS < I.lo; omega)
      rwa [toReal_zero] at this
    have ham : a ≤ m := toReal_mono hlo_c0
    have hmb : m ≤ b := toReal_mono hc0_hi
    have hm_Iv : mIv.Mem m := MIv.const_sound t.c0
    have ha_Iv : aIv.Mem a := MIv.const_sound I.lo
    have hb_Iv : bIv.Mem b := MIv.const_sound I.hi
    have him1 : im1.Mem m⁻¹ := MIv.inv_sound hm_Iv
    have him3 : im3.Mem (m⁻¹ ^ 3) := MIv.invCube_sound hm_Iv
    have him4 : im4.Mem (m⁻¹ ^ 4) := by
      have h := MIv.mul_sound him3 him1
      have heq : m⁻¹ ^ 3 * m⁻¹ = m⁻¹ ^ 4 := by ring
      rwa [heq] at h
    have him5 : im5.Mem (m⁻¹ ^ 5) := by
      have h := MIv.mul_sound him4 him1
      have heq : m⁻¹ ^ 4 * m⁻¹ = m⁻¹ ^ 5 := by ring
      rwa [heq] at h
    have hk3 : k3.Mem 3 := by
      have h : toReal (BIAS + 3 * SCALE) = 3 := by
        unfold toReal; push_cast; field_simp [scale_ne_zero]; ring
      rw [← h]; exact MIv.const_sound _
    have hk6 : k6.Mem 6 := by
      have h : toReal (BIAS + 6 * SCALE) = 6 := by
        unfold toReal; push_cast; field_simp [scale_ne_zero]; ring
      rw [← h]; exact MIv.const_sound _
    have hc1 : c1.Mem (-(3 * m⁻¹ ^ 4)) := MIv.neg_sound (MIv.mul_sound hk3 him4)
    have hc2 : c2.Mem (6 * m⁻¹ ^ 5) := MIv.mul_sound hk6 him5
    have hra : ra.Mem (a⁻¹ ^ 3 - Protect4.invCubeT2 m a) :=
      MIv.sub_sound (MIv.invCube_sound ha_Iv) (invCubeT2Iv_sound him3 hc1 hc2 hm_Iv ha_Iv)
    have hrb : rb.Mem (b⁻¹ ^ 3 - Protect4.invCubeT2 m b) :=
      MIv.sub_sound (MIv.invCube_sound hb_Iv) (invCubeT2Iv_sound him3 hc1 hc2 hm_Iv hb_Iv)
    have hcomp := TM2_5.compT2_sound (φ := fun x => x⁻¹ ^ 3) (m := t.c0) (rem := rem)
      (g0 := m⁻¹ ^ 3) (g1 := -(3 * m⁻¹ ^ 4)) (g2 := 6 * m⁻¹ ^ 5)
      ht him3 hc1 hc2 ?_
    · exact hcomp hok
    · intro z hz
      rcases t.bound_sound ht hz hIok with ⟨_, _, hat, htb⟩
      have hbd := Protect4.invCube_sub_invCubeT2_bounds ha_pos ham hmb hat htb
      have hteq : m⁻¹ ^ 3 + -(3 * m⁻¹ ^ 4) * (f z - m) + (6 * m⁻¹ ^ 5) * (f z - m) ^ 2 =
          Protect4.invCubeT2 m (f z) := by
        unfold Protect4.invCubeT2; ring
      rw [hteq]
      exact MIv.join_sound_between hrb hra hbd.1 hbd.2
  · simp [h1, TM2_5.top] at hok

private lemma sqrtT2Iv_sound {c0 c1 c2 mIv xIv : MIv} {m x : ℝ}
    (h0 : c0.Mem (Real.sqrt m))
    (h1 : c1.Mem ((2 * Real.sqrt m)⁻¹))
    (h2 : c2.Mem (-((8 * Real.sqrt m * m)⁻¹)))
    (hm : mIv.Mem m) (hx : xIv.Mem x) :
    (sqrtT2Iv c0 c1 c2 mIv xIv).Mem (Protect4.sqrtT2 m x) := by
  have heq : Protect4.sqrtT2 m x =
      Real.sqrt m + (2 * Real.sqrt m)⁻¹ * (x - m) +
        -((8 * Real.sqrt m * m)⁻¹) * (x - m) ^ 2 := by
    unfold Protect4.sqrtT2; ring
  rw [heq]
  exact MIv.add_sound (MIv.add_sound h0 (MIv.mul_sound h1 (MIv.sub_sound hx hm)))
    (MIv.mul_sound h2 (MIv.sq_sound (MIv.sub_sound hx hm)))

theorem TM2_5.sqrtExact_sound {t : TM2_5} {f : (Fin 5 → ℝ) → ℝ} (ht : t.Mem f)
    (hnn : ∀ z : Fin 5 → ℝ, (∀ i, |z i| ≤ 1) → 0 ≤ f z) :
    t.sqrtExact.Mem (fun z => Real.sqrt (f z)) := by
  intro hok
  unfold TM2_5.sqrtExact at hok ⊢
  set I := t.bound
  by_cases h1 : (t.ok && I.ok && (BIAS + 1).ble I.hi) = true
  · simp only [h1, ↓reduceIte] at hok ⊢
    simp only [Bool.and_eq_true, Nat.ble_eq] at h1
    rcases h1 with ⟨⟨_, hIok⟩, _⟩
    set aN := if BIAS.ble I.lo then I.lo else BIAS
    set bN := I.hi
    set mN := if (BIAS + 1).ble t.c0 && aN.ble t.c0 && t.c0.ble bN then t.c0
              else (aN + bN + 1) >>> 1
    by_cases h2 : ((BIAS + 1).ble mN && aN.ble mN && mN.ble bN) = true
    · simp only [h2, ↓reduceIte] at hok ⊢
      simp only [Bool.and_eq_true, Nat.ble_eq] at h2
      rcases h2 with ⟨⟨hm_posN, hamN⟩, hmbN⟩
      set mIv := MIv.const mN; set aIv := MIv.const aN; set bIv := MIv.const bN
      set sm := mIv.sqrt
      set k2 := MIv.const (BIAS + 2 * SCALE); set k8 := MIv.const (BIAS + 8 * SCALE)
      set c1 := (k2.mul sm).inv; set c2 := ((k8.mul sm).mul mIv).inv.neg
      set ra := aIv.sqrt.sub (sqrtT2Iv sm c1 c2 mIv aIv)
      set rb := bIv.sqrt.sub (sqrtT2Iv sm c1 c2 mIv bIv)
      set rem := ra.join rb
      set m := toReal mN; set a := toReal aN; set b := toReal bN
      have ha_nn : 0 ≤ a := by
        dsimp [a, aN]
        split_ifs with hge
        · rw [← toReal_zero]; exact toReal_mono (Nat.ble_eq.mp hge)
        · rw [toReal_zero]
      have hm_pos : 0 < m := by
        have : toReal ZERO < toReal mN := toReal_lt_toReal (by change BIAS < mN; omega)
        rwa [toReal_zero] at this
      have ham : a ≤ m := toReal_mono hamN
      have hmb : m ≤ b := toReal_mono hmbN
      have hb_nn : 0 ≤ b := (ha_nn.trans ham).trans hmb
      have hm_Iv : mIv.Mem m := MIv.const_sound mN
      have ha_Iv : aIv.Mem a := MIv.const_sound aN
      have hb_Iv : bIv.Mem b := MIv.const_sound bN
      have hsm : sm.Mem (Real.sqrt m) := MIv.sqrt_sound hm_Iv hm_pos.le
      have hk2 : k2.Mem 2 := by
        have h : toReal (BIAS + 2 * SCALE) = 2 := by
          unfold toReal; push_cast; field_simp [scale_ne_zero]; ring
        rw [← h]; exact MIv.const_sound _
      have hk8 : k8.Mem 8 := by
        have h : toReal (BIAS + 8 * SCALE) = 8 := by
          unfold toReal; push_cast; field_simp [scale_ne_zero]; ring
        rw [← h]; exact MIv.const_sound _
      have hc1 : c1.Mem ((2 * Real.sqrt m)⁻¹) := MIv.inv_sound (MIv.mul_sound hk2 hsm)
      have hc2 : c2.Mem (-((8 * Real.sqrt m * m)⁻¹)) :=
        MIv.neg_sound (MIv.inv_sound (MIv.mul_sound (MIv.mul_sound hk8 hsm) hm_Iv))
      have hra : ra.Mem (Real.sqrt a - Protect4.sqrtT2 m a) :=
        MIv.sub_sound (MIv.sqrt_sound ha_Iv ha_nn) (sqrtT2Iv_sound hsm hc1 hc2 hm_Iv ha_Iv)
      have hrb : rb.Mem (Real.sqrt b - Protect4.sqrtT2 m b) :=
        MIv.sub_sound (MIv.sqrt_sound hb_Iv hb_nn) (sqrtT2Iv_sound hsm hc1 hc2 hm_Iv hb_Iv)
      have hcomp := TM2_5.compT2_sound (φ := Real.sqrt) (m := mN) (rem := rem)
        (g0 := Real.sqrt m) (g1 := (2 * Real.sqrt m)⁻¹) (g2 := -((8 * Real.sqrt m * m)⁻¹))
        ht hsm hc1 hc2 ?_
      · exact hcomp hok
      · intro z hz
        rcases t.bound_sound ht hz hIok with ⟨_, _, hlo, htb⟩
        have hat : a ≤ f z := by
          dsimp [a, aN]
          split_ifs
          · exact hlo
          · rw [toReal_zero]; exact hnn z hz
        have hbd := Protect4.sqrt_sub_sqrtT2_bounds ha_nn hm_pos ham hmb hat htb
        have hteq : Real.sqrt m + (2 * Real.sqrt m)⁻¹ * (f z - m) +
            -((8 * Real.sqrt m * m)⁻¹) * (f z - m) ^ 2 = Protect4.sqrtT2 m (f z) := by
          unfold Protect4.sqrtT2; ring
        rw [hteq]
        exact MIv.join_sound_between hra hrb hbd.1 hbd.2
    · simp [h2, TM2_5.top] at hok
  · simp [h1, TM2_5.top] at hok

/-! ### 4. Five-Variable Degree-3 Taylor Model `TM3_5` (56 Flat `Nat` Coefficients) -/

/-- Helper: signed conditional negation (`+a` if `right = true`, `-a` if `right = false`). -/
@[inline] def nsign (right : Bool) (a : Nat) : Nat :=
  if right then a else nneg a

lemma nsign_props (right : Bool) {a : Nat} (ha : inRange a = true) :
    inRange (nsign right a) = true ∧
    toReal (nsign right a) = (if right then (1 : ℝ) else -1) * toReal a := by
  cases right
  · simp only [nsign, Bool.false_eq_true, ↓reduceIte]
    have ⟨h2b, hir⟩ := nneg_inRange ha
    exact ⟨hir, by rw [nneg_toReal h2b]; ring⟩
  · simp [nsign, ha]

/-- Helper: `3/8 * a ≈ a/4 + a/8` using two exact bit-shifts (`≤ 2 ULP` error, zero `nmul`). -/
@[inline] def nthreeEighths (a : Nat) : Nat :=
  nadd (nshr a 2) (nshr a 3)

lemma nthreeEighths_props {a : Nat} (ha : inRange a = true) :
    nabs (nthreeEighths a) ≤ 2 * MAX_V ∧
    |toReal (nthreeEighths a) - (3 / 8 : ℝ) * toReal a| ≤ radReal 2 := by
  have ⟨hr2, he2⟩ := nshr_err 2 ha
  have ⟨hr3, he3⟩ := nshr_err 3 ha
  have hn2 := nabs_le_of_inRange hr2
  have hn3 := nabs_le_of_inRange hr3
  have ⟨hmB, _, _, _, _, _, _, _, _, _, _, _⟩ := const_le_bias
  have h2m : 2 * MAX_V ≤ BIAS := by norm_num [MAX_V, BIAS]
  have ⟨hsum, hn⟩ := nadd_nabs_le hn2 hn3 (by omega : MAX_V + MAX_V ≤ BIAS)
  refine ⟨by unfold nthreeEighths; omega, ?_⟩
  unfold nthreeEighths
  rw [nadd_toReal hsum]
  have h1 : toReal (nshr a 2) + toReal (nshr a 3) - (3 / 8 : ℝ) * toReal a =
      (toReal (nshr a 2) - toReal a / (2 : ℝ) ^ 2) +
      (toReal (nshr a 3) - toReal a / (2 : ℝ) ^ 3) := by ring
  rw [h1]
  have hr : radReal 1 + radReal 1 = radReal 2 := by rw [← radReal_add]
  exact (abs_add_le _ _).trans (by linarith only [he2, he3, hr])

/-- Helper: `2 * nmul a1 b1 + 2 * nmul a2 b2 + 2 * nmul a3 b3` (3 `nmul`s, `≤ 6 ULP`). -/
@[inline] def sq3_3 (a1 b1 a2 b2 a3 b3 : Nat) : Nat :=
  nadd (nadd (smul2 a1 b1) (smul2 a2 b2)) (smul2 a3 b3)

/-- Helper: `2 * nmul a1 b1 + ... + 2 * nmul a4 b4` (4 `nmul`s, `≤ 8 ULP`). -/
@[inline] def sq3_4 (a1 b1 a2 b2 a3 b3 a4 b4 : Nat) : Nat :=
  nadd (nadd (smul2 a1 b1) (smul2 a2 b2)) (nadd (smul2 a3 b3) (smul2 a4 b4))

lemma sq3_3_props {a1 b1 a2 b2 a3 b3 : Nat}
    (ha1 : inRange a1 = true) (hb1 : inRange b1 = true)
    (ha2 : inRange a2 = true) (hb2 : inRange b2 = true)
    (ha3 : inRange a3 = true) (hb3 : inRange b3 = true) :
    |toReal (sq3_3 a1 b1 a2 b2 a3 b3) -
      (2 * (toReal a1 * toReal b1) + 2 * (toReal a2 * toReal b2) +
       2 * (toReal a3 * toReal b3))| ≤ radReal 6 := by
  have ⟨n1, e1⟩ := smul2_props ha1 hb1
  have ⟨n2, e2⟩ := smul2_props ha2 hb2
  have ⟨n3, e3⟩ := smul2_props ha3 hb3
  have ⟨_, _, _, _, h4p, h6p, _, _, _, _, _, _⟩ := const_le_bias
  have ⟨s12, n12⟩ := nadd_nabs_le n1 n2 (by omega : 2 * PROD_CAP + 2 * PROD_CAP ≤ BIAS)
  have ⟨s123, _⟩ := nadd_nabs_le n12 n3
    (by omega : (2 * PROD_CAP + 2 * PROD_CAP) + 2 * PROD_CAP ≤ BIAS)
  unfold sq3_3
  rw [nadd_toReal s123, nadd_toReal s12]
  have hid : toReal (smul2 a1 b1) + toReal (smul2 a2 b2) + toReal (smul2 a3 b3) -
      (2 * (toReal a1 * toReal b1) + 2 * (toReal a2 * toReal b2) +
       2 * (toReal a3 * toReal b3)) =
      (toReal (smul2 a1 b1) - 2 * (toReal a1 * toReal b1)) +
      (toReal (smul2 a2 b2) - 2 * (toReal a2 * toReal b2)) +
      (toReal (smul2 a3 b3) - 2 * (toReal a3 * toReal b3)) := by ring
  rw [hid]
  have t1 := abs_add_le
    ((toReal (smul2 a1 b1) - 2 * (toReal a1 * toReal b1)) +
     (toReal (smul2 a2 b2) - 2 * (toReal a2 * toReal b2)))
    (toReal (smul2 a3 b3) - 2 * (toReal a3 * toReal b3))
  have t2 := abs_add_le
    (toReal (smul2 a1 b1) - 2 * (toReal a1 * toReal b1))
    (toReal (smul2 a2 b2) - 2 * (toReal a2 * toReal b2))
  have hr6 : radReal 2 + radReal 2 + radReal 2 = radReal 6 := by simp only [← radReal_add]
  linarith only [t1, t2, e1, e2, e3, hr6]

lemma sq3_4_props {a1 b1 a2 b2 a3 b3 a4 b4 : Nat}
    (ha1 : inRange a1 = true) (hb1 : inRange b1 = true)
    (ha2 : inRange a2 = true) (hb2 : inRange b2 = true)
    (ha3 : inRange a3 = true) (hb3 : inRange b3 = true)
    (ha4 : inRange a4 = true) (hb4 : inRange b4 = true) :
    |toReal (sq3_4 a1 b1 a2 b2 a3 b3 a4 b4) -
      (2 * (toReal a1 * toReal b1) + 2 * (toReal a2 * toReal b2) +
       2 * (toReal a3 * toReal b3) + 2 * (toReal a4 * toReal b4))| ≤ radReal 8 := by
  have ⟨n1, e1⟩ := smul2_props ha1 hb1
  have ⟨n2, e2⟩ := smul2_props ha2 hb2
  have ⟨n3, e3⟩ := smul2_props ha3 hb3
  have ⟨n4, e4⟩ := smul2_props ha4 hb4
  have ⟨_, _, _, _, h4p, _, h8p, _, _, _, _, _⟩ := const_le_bias
  have ⟨s12, n12⟩ := nadd_nabs_le n1 n2 (by omega : 2 * PROD_CAP + 2 * PROD_CAP ≤ BIAS)
  have ⟨s34, n34⟩ := nadd_nabs_le n3 n4 (by omega : 2 * PROD_CAP + 2 * PROD_CAP ≤ BIAS)
  have ⟨sall, _⟩ := nadd_nabs_le n12 n34
    (by omega : (2 * PROD_CAP + 2 * PROD_CAP) + (2 * PROD_CAP + 2 * PROD_CAP) ≤ BIAS)
  unfold sq3_4
  rw [nadd_toReal sall, nadd_toReal s12, nadd_toReal s34]
  have hid : toReal (smul2 a1 b1) + toReal (smul2 a2 b2) +
      (toReal (smul2 a3 b3) + toReal (smul2 a4 b4)) -
      (2 * (toReal a1 * toReal b1) + 2 * (toReal a2 * toReal b2) +
       2 * (toReal a3 * toReal b3) + 2 * (toReal a4 * toReal b4)) =
      ((toReal (smul2 a1 b1) - 2 * (toReal a1 * toReal b1)) +
       (toReal (smul2 a2 b2) - 2 * (toReal a2 * toReal b2))) +
      ((toReal (smul2 a3 b3) - 2 * (toReal a3 * toReal b3)) +
       (toReal (smul2 a4 b4) - 2 * (toReal a4 * toReal b4))) := by ring
  rw [hid]
  have t1 := abs_add_le
    ((toReal (smul2 a1 b1) - 2 * (toReal a1 * toReal b1)) +
     (toReal (smul2 a2 b2) - 2 * (toReal a2 * toReal b2)))
    ((toReal (smul2 a3 b3) - 2 * (toReal a3 * toReal b3)) +
     (toReal (smul2 a4 b4) - 2 * (toReal a4 * toReal b4)))
  have t2 := abs_add_le
    (toReal (smul2 a1 b1) - 2 * (toReal a1 * toReal b1))
    (toReal (smul2 a2 b2) - 2 * (toReal a2 * toReal b2))
  have t3 := abs_add_le
    (toReal (smul2 a3 b3) - 2 * (toReal a3 * toReal b3))
    (toReal (smul2 a4 b4) - 2 * (toReal a4 * toReal b4))
  have hr8 : radReal 2 + radReal 2 + radReal 2 + radReal 2 = radReal 8 := by
    simp only [← radReal_add]
  linarith only [t1, t2, t3, e1, e2, e3, e4, hr8]

private lemma abs_sum7_le (x0 x1 x2 x3 x4 x5 x6 : ℝ) :
    |x0 + x1 + x2 + x3 + x4 + x5 + x6| ≤ |x0| + |x1| + |x2| + |x3| + |x4| + |x5| + |x6| := by
  have h1 := abs_add_le (x0 + x1 + x2 + x3 + x4 + x5) x6
  have h2 := abs_add_le (x0 + x1 + x2 + x3 + x4) x5
  have h3 := abs_sum5_le x0 x1 x2 x3 x4
  linarith only [h1, h2, h3]

/-- Flat 56-coefficient degree-3 Taylor model in 5 variables on `[-1, 1]^5`. -/
structure TM3_5 where
  c0 : Nat
  c1_0 : Nat
  c1_1 : Nat
  c1_2 : Nat
  c1_3 : Nat
  c1_4 : Nat
  c2_00 : Nat
  c2_01 : Nat
  c2_02 : Nat
  c2_03 : Nat
  c2_04 : Nat
  c2_11 : Nat
  c2_12 : Nat
  c2_13 : Nat
  c2_14 : Nat
  c2_22 : Nat
  c2_23 : Nat
  c2_24 : Nat
  c2_33 : Nat
  c2_34 : Nat
  c2_44 : Nat
  c3_000 : Nat
  c3_001 : Nat
  c3_002 : Nat
  c3_003 : Nat
  c3_004 : Nat
  c3_011 : Nat
  c3_012 : Nat
  c3_013 : Nat
  c3_014 : Nat
  c3_022 : Nat
  c3_023 : Nat
  c3_024 : Nat
  c3_033 : Nat
  c3_034 : Nat
  c3_044 : Nat
  c3_111 : Nat
  c3_112 : Nat
  c3_113 : Nat
  c3_114 : Nat
  c3_122 : Nat
  c3_123 : Nat
  c3_124 : Nat
  c3_133 : Nat
  c3_134 : Nat
  c3_144 : Nat
  c3_222 : Nat
  c3_223 : Nat
  c3_224 : Nat
  c3_233 : Nat
  c3_234 : Nat
  c3_244 : Nat
  c3_333 : Nat
  c3_334 : Nat
  c3_344 : Nat
  c3_444 : Nat
  rad : Nat
  ok : Bool
  deriving Repr, DecidableEq

/-- Degree-grouped range checks for `TM3_5`. -/
@[inline] def TM3_5.allInRange0 (t : TM3_5) : Bool := inRange t.c0
@[inline] def TM3_5.allInRange1 (t : TM3_5) : Bool :=
  inRange t.c1_0 && inRange t.c1_1 && inRange t.c1_2 && inRange t.c1_3 && inRange t.c1_4
@[inline] def TM3_5.allInRange2_0 (t : TM3_5) : Bool :=
  inRange t.c2_00 && inRange t.c2_01 && inRange t.c2_02 && inRange t.c2_03 && inRange t.c2_04
@[inline] def TM3_5.allInRange2_1 (t : TM3_5) : Bool :=
  inRange t.c2_11 && inRange t.c2_12 && inRange t.c2_13 && inRange t.c2_14 && inRange t.c2_22
@[inline] def TM3_5.allInRange2_2 (t : TM3_5) : Bool :=
  inRange t.c2_23 && inRange t.c2_24 && inRange t.c2_33 && inRange t.c2_34 && inRange t.c2_44
@[inline] def TM3_5.allInRange2 (t : TM3_5) : Bool :=
  t.allInRange2_0 && t.allInRange2_1 && t.allInRange2_2
@[inline] def TM3_5.allInRange3_0 (t : TM3_5) : Bool :=
  inRange t.c3_000 && inRange t.c3_001 && inRange t.c3_002 && inRange t.c3_003 && inRange t.c3_004
@[inline] def TM3_5.allInRange3_1 (t : TM3_5) : Bool :=
  inRange t.c3_011 && inRange t.c3_012 && inRange t.c3_013 && inRange t.c3_014 && inRange t.c3_022
@[inline] def TM3_5.allInRange3_2 (t : TM3_5) : Bool :=
  inRange t.c3_023 && inRange t.c3_024 && inRange t.c3_033 && inRange t.c3_034 && inRange t.c3_044
@[inline] def TM3_5.allInRange3_3 (t : TM3_5) : Bool :=
  inRange t.c3_111 && inRange t.c3_112 && inRange t.c3_113 && inRange t.c3_114 && inRange t.c3_122
@[inline] def TM3_5.allInRange3_4 (t : TM3_5) : Bool :=
  inRange t.c3_123 && inRange t.c3_124 && inRange t.c3_133 && inRange t.c3_134 && inRange t.c3_144
@[inline] def TM3_5.allInRange3_5 (t : TM3_5) : Bool :=
  inRange t.c3_222 && inRange t.c3_223 && inRange t.c3_224 && inRange t.c3_233 && inRange t.c3_234
@[inline] def TM3_5.allInRange3_6 (t : TM3_5) : Bool :=
  inRange t.c3_244 && inRange t.c3_333 && inRange t.c3_334 && inRange t.c3_344 && inRange t.c3_444
@[inline] def TM3_5.allInRange3 (t : TM3_5) : Bool :=
  t.allInRange3_0 && t.allInRange3_1 && t.allInRange3_2 && t.allInRange3_3 &&
  t.allInRange3_4 && t.allInRange3_5 && t.allInRange3_6
@[inline] def TM3_5.allInRange (t : TM3_5) : Bool :=
  t.allInRange0 && t.allInRange1 && t.allInRange2 && t.allInRange3

/-- Degree-0, 1, 2, 3 homogeneous polynomial evaluators for `TM3_5`. -/
noncomputable def TM3_5.eval0 (t : TM3_5) : ℝ := toReal t.c0
noncomputable def TM3_5.eval1 (t : TM3_5) (z : Fin 5 → ℝ) : ℝ :=
  toReal t.c1_0 * z 0 +
  toReal t.c1_1 * z 1 +
  toReal t.c1_2 * z 2 +
  toReal t.c1_3 * z 3 +
  toReal t.c1_4 * z 4
noncomputable def TM3_5.eval2_0 (t : TM3_5) (z : Fin 5 → ℝ) : ℝ :=
  toReal t.c2_00 * (z 0 * z 0) +
  toReal t.c2_01 * (z 0 * z 1) +
  toReal t.c2_02 * (z 0 * z 2) +
  toReal t.c2_03 * (z 0 * z 3) +
  toReal t.c2_04 * (z 0 * z 4)
noncomputable def TM3_5.eval2_1 (t : TM3_5) (z : Fin 5 → ℝ) : ℝ :=
  toReal t.c2_11 * (z 1 * z 1) +
  toReal t.c2_12 * (z 1 * z 2) +
  toReal t.c2_13 * (z 1 * z 3) +
  toReal t.c2_14 * (z 1 * z 4) +
  toReal t.c2_22 * (z 2 * z 2)
noncomputable def TM3_5.eval2_2 (t : TM3_5) (z : Fin 5 → ℝ) : ℝ :=
  toReal t.c2_23 * (z 2 * z 3) +
  toReal t.c2_24 * (z 2 * z 4) +
  toReal t.c2_33 * (z 3 * z 3) +
  toReal t.c2_34 * (z 3 * z 4) +
  toReal t.c2_44 * (z 4 * z 4)
noncomputable def TM3_5.eval2 (t : TM3_5) (z : Fin 5 → ℝ) : ℝ :=
  t.eval2_0 z + t.eval2_1 z + t.eval2_2 z
noncomputable def TM3_5.eval3_0 (t : TM3_5) (z : Fin 5 → ℝ) : ℝ :=
  toReal t.c3_000 * (z 0 * z 0 * z 0) +
  toReal t.c3_001 * (z 0 * z 0 * z 1) +
  toReal t.c3_002 * (z 0 * z 0 * z 2) +
  toReal t.c3_003 * (z 0 * z 0 * z 3) +
  toReal t.c3_004 * (z 0 * z 0 * z 4)
noncomputable def TM3_5.eval3_1 (t : TM3_5) (z : Fin 5 → ℝ) : ℝ :=
  toReal t.c3_011 * (z 0 * z 1 * z 1) +
  toReal t.c3_012 * (z 0 * z 1 * z 2) +
  toReal t.c3_013 * (z 0 * z 1 * z 3) +
  toReal t.c3_014 * (z 0 * z 1 * z 4) +
  toReal t.c3_022 * (z 0 * z 2 * z 2)
noncomputable def TM3_5.eval3_2 (t : TM3_5) (z : Fin 5 → ℝ) : ℝ :=
  toReal t.c3_023 * (z 0 * z 2 * z 3) +
  toReal t.c3_024 * (z 0 * z 2 * z 4) +
  toReal t.c3_033 * (z 0 * z 3 * z 3) +
  toReal t.c3_034 * (z 0 * z 3 * z 4) +
  toReal t.c3_044 * (z 0 * z 4 * z 4)
noncomputable def TM3_5.eval3_3 (t : TM3_5) (z : Fin 5 → ℝ) : ℝ :=
  toReal t.c3_111 * (z 1 * z 1 * z 1) +
  toReal t.c3_112 * (z 1 * z 1 * z 2) +
  toReal t.c3_113 * (z 1 * z 1 * z 3) +
  toReal t.c3_114 * (z 1 * z 1 * z 4) +
  toReal t.c3_122 * (z 1 * z 2 * z 2)
noncomputable def TM3_5.eval3_4 (t : TM3_5) (z : Fin 5 → ℝ) : ℝ :=
  toReal t.c3_123 * (z 1 * z 2 * z 3) +
  toReal t.c3_124 * (z 1 * z 2 * z 4) +
  toReal t.c3_133 * (z 1 * z 3 * z 3) +
  toReal t.c3_134 * (z 1 * z 3 * z 4) +
  toReal t.c3_144 * (z 1 * z 4 * z 4)
noncomputable def TM3_5.eval3_5 (t : TM3_5) (z : Fin 5 → ℝ) : ℝ :=
  toReal t.c3_222 * (z 2 * z 2 * z 2) +
  toReal t.c3_223 * (z 2 * z 2 * z 3) +
  toReal t.c3_224 * (z 2 * z 2 * z 4) +
  toReal t.c3_233 * (z 2 * z 3 * z 3) +
  toReal t.c3_234 * (z 2 * z 3 * z 4)
noncomputable def TM3_5.eval3_6 (t : TM3_5) (z : Fin 5 → ℝ) : ℝ :=
  toReal t.c3_244 * (z 2 * z 4 * z 4) +
  toReal t.c3_333 * (z 3 * z 3 * z 3) +
  toReal t.c3_334 * (z 3 * z 3 * z 4) +
  toReal t.c3_344 * (z 3 * z 4 * z 4) +
  toReal t.c3_444 * (z 4 * z 4 * z 4)
noncomputable def TM3_5.eval3 (t : TM3_5) (z : Fin 5 → ℝ) : ℝ :=
  t.eval3_0 z + t.eval3_1 z + t.eval3_2 z + t.eval3_3 z +
  t.eval3_4 z + t.eval3_5 z + t.eval3_6 z
noncomputable def TM3_5.evalPoly (t : TM3_5) (z : Fin 5 → ℝ) : ℝ :=
  t.eval0 + t.eval1 z + t.eval2 z + t.eval3 z

/-- Unconditional membership predicate for `TM3_5` on `[-1, 1]^5`. -/
def TM3_5.Mem (t : TM3_5) (f : (Fin 5 → ℝ) → ℝ) : Prop :=
  t.ok = true → t.allInRange = true ∧
    ∀ z : Fin 5 → ℝ, (∀ i, |z i| ≤ 1) → |f z - t.evalPoly z| ≤ radReal t.rad

/-- Sentinel unbounded `TM3_5`. -/
@[inline] def TM3_5.top : TM3_5 :=
  ⟨ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
   ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
   ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
   ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
   ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
   ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
   ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
   0, false⟩

/-- Construct a `TM3_5` with automatic coefficient range check. -/
@[inline] def TM3_5.withCheck (t : TM3_5) (ok : Bool) : TM3_5 :=
  { t with ok := ok && t.allInRange }

/-- Constant `TM3_5`. -/
@[inline] def TM3_5.const (a : Nat) : TM3_5 :=
  TM3_5.withCheck ⟨a,
    ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
    ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
    ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
    ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
    ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
    ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
    ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
    0, true⟩ true

/-- Convert an interval `MIv` into a constant-plus-radius `TM3_5`. -/
@[inline] def TM3_5.fromIv (I : MIv) : TM3_5 :=
  if I.ok then
    let (m, r) := I.midRad
    TM3_5.withCheck ⟨m,
      ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
      ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
      ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
      ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
      ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
      ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
      ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
      r, true⟩ true
  else TM3_5.top

/-- Affine coordinate variable `z ↦ mid + halfW * z_ax` for `ax : Fin 5`. -/
@[inline] def TM3_5.var (ax : Fin 5) (mid halfW : Nat) : TM3_5 :=
  let c1_0 := if ax.val.beq 0 then halfW else ZERO
  let c1_1 := if ax.val.beq 1 then halfW else ZERO
  let c1_2 := if ax.val.beq 2 then halfW else ZERO
  let c1_3 := if ax.val.beq 3 then halfW else ZERO
  let c1_4 := if ax.val.beq 4 then halfW else ZERO
  TM3_5.withCheck ⟨mid, c1_0, c1_1, c1_2, c1_3, c1_4,
    ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
    ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
    ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
    ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
    ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
    ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ZERO,
    ZERO, ZERO, 0, true⟩ true

/-- L1 norms of homogeneous degree-0, 1, 2, 3 parts of `TM3_5`. -/
@[inline] def TM3_5.mag0 (t : TM3_5) : Nat := nabs t.c0
@[inline] def TM3_5.mag1 (t : TM3_5) : Nat :=
  nabs t.c1_0 + nabs t.c1_1 + nabs t.c1_2 + nabs t.c1_3 + nabs t.c1_4
@[inline] def TM3_5.mag2_0 (t : TM3_5) : Nat :=
  nabs t.c2_00 + nabs t.c2_01 + nabs t.c2_02 + nabs t.c2_03 + nabs t.c2_04
@[inline] def TM3_5.mag2_1 (t : TM3_5) : Nat :=
  nabs t.c2_11 + nabs t.c2_12 + nabs t.c2_13 + nabs t.c2_14 + nabs t.c2_22
@[inline] def TM3_5.mag2_2 (t : TM3_5) : Nat :=
  nabs t.c2_23 + nabs t.c2_24 + nabs t.c2_33 + nabs t.c2_34 + nabs t.c2_44
@[inline] def TM3_5.mag2 (t : TM3_5) : Nat := t.mag2_0 + t.mag2_1 + t.mag2_2
@[inline] def TM3_5.mag3_0 (t : TM3_5) : Nat :=
  nabs t.c3_000 + nabs t.c3_001 + nabs t.c3_002 + nabs t.c3_003 + nabs t.c3_004
@[inline] def TM3_5.mag3_1 (t : TM3_5) : Nat :=
  nabs t.c3_011 + nabs t.c3_012 + nabs t.c3_013 + nabs t.c3_014 + nabs t.c3_022
@[inline] def TM3_5.mag3_2 (t : TM3_5) : Nat :=
  nabs t.c3_023 + nabs t.c3_024 + nabs t.c3_033 + nabs t.c3_034 + nabs t.c3_044
@[inline] def TM3_5.mag3_3 (t : TM3_5) : Nat :=
  nabs t.c3_111 + nabs t.c3_112 + nabs t.c3_113 + nabs t.c3_114 + nabs t.c3_122
@[inline] def TM3_5.mag3_4 (t : TM3_5) : Nat :=
  nabs t.c3_123 + nabs t.c3_124 + nabs t.c3_133 + nabs t.c3_134 + nabs t.c3_144
@[inline] def TM3_5.mag3_5 (t : TM3_5) : Nat :=
  nabs t.c3_222 + nabs t.c3_223 + nabs t.c3_224 + nabs t.c3_233 + nabs t.c3_234
@[inline] def TM3_5.mag3_6 (t : TM3_5) : Nat :=
  nabs t.c3_244 + nabs t.c3_333 + nabs t.c3_334 + nabs t.c3_344 + nabs t.c3_444
@[inline] def TM3_5.mag3 (t : TM3_5) : Nat :=
  t.mag3_0 + t.mag3_1 + t.mag3_2 + t.mag3_3 + t.mag3_4 + t.mag3_5 + t.mag3_6

/-- Sharp interval enclosure of `TM3_5` over `[-1, 1]^5` (uses `z_i^2 ∈ [0, 1]` on diagonals). -/
@[inline] def TM3_5.bound (t : TM3_5) : MIv :=
  if t.ok then
    let off2 := nabs t.c2_01 +
      nabs t.c2_02 +
      nabs t.c2_03 +
      nabs t.c2_04 +
      nabs t.c2_12 +
      nabs t.c2_13 +
      nabs t.c2_14 +
      nabs t.c2_23 +
      nabs t.c2_24 +
      nabs t.c2_34
    let linOff := t.mag1 + off2 + t.mag3
    let dPos := nposPart t.c2_00 + nposPart t.c2_11 + nposPart t.c2_22 +
      nposPart t.c2_33 + nposPart t.c2_44
    let dNeg := nnegPart t.c2_00 + nnegPart t.c2_11 + nnegPart t.c2_22 +
      nnegPart t.c2_33 + nnegPart t.c2_44
    let loSub := linOff + dNeg + t.rad
    let hiAdd := linOff + dPos + t.rad
    if loSub.ble t.c0 then
      MIv.mkChecked (t.c0 - loSub) (t.c0 + hiAdd) true
    else MIv.top
  else MIv.top

/-- Strictly positive check on `[-1, 1]^5`. -/
@[inline] def TM3_5.isPos (t : TM3_5) : Bool := t.bound.isPos

/-- Exact negation of `TM3_5`. -/
def TM3_5.neg (t : TM3_5) : TM3_5 :=
  if t.ok then
    TM3_5.withCheck ⟨
      nneg t.c0, nneg t.c1_0, nneg t.c1_1, nneg t.c1_2,
      nneg t.c1_3, nneg t.c1_4, nneg t.c2_00, nneg t.c2_01,
      nneg t.c2_02, nneg t.c2_03, nneg t.c2_04, nneg t.c2_11,
      nneg t.c2_12, nneg t.c2_13, nneg t.c2_14, nneg t.c2_22,
      nneg t.c2_23, nneg t.c2_24, nneg t.c2_33, nneg t.c2_34,
      nneg t.c2_44, nneg t.c3_000, nneg t.c3_001, nneg t.c3_002,
      nneg t.c3_003, nneg t.c3_004, nneg t.c3_011, nneg t.c3_012,
      nneg t.c3_013, nneg t.c3_014, nneg t.c3_022, nneg t.c3_023,
      nneg t.c3_024, nneg t.c3_033, nneg t.c3_034, nneg t.c3_044,
      nneg t.c3_111, nneg t.c3_112, nneg t.c3_113, nneg t.c3_114,
      nneg t.c3_122, nneg t.c3_123, nneg t.c3_124, nneg t.c3_133,
      nneg t.c3_134, nneg t.c3_144, nneg t.c3_222, nneg t.c3_223,
      nneg t.c3_224, nneg t.c3_233, nneg t.c3_234, nneg t.c3_244,
      nneg t.c3_333, nneg t.c3_334, nneg t.c3_344, nneg t.c3_444,
      t.rad, true⟩ true
  else TM3_5.top

/-- Scalar multiplication of `TM3_5` by `s` (`56` `nmul`s). -/
def TM3_5.scale (s : Nat) (t : TM3_5) : TM3_5 :=
  if t.ok && inRange s then
    TM3_5.withCheck ⟨
      nmul s t.c0, nmul s t.c1_0, nmul s t.c1_1, nmul s t.c1_2,
      nmul s t.c1_3, nmul s t.c1_4, nmul s t.c2_00, nmul s t.c2_01,
      nmul s t.c2_02, nmul s t.c2_03, nmul s t.c2_04, nmul s t.c2_11,
      nmul s t.c2_12, nmul s t.c2_13, nmul s t.c2_14, nmul s t.c2_22,
      nmul s t.c2_23, nmul s t.c2_24, nmul s t.c2_33, nmul s t.c2_34,
      nmul s t.c2_44, nmul s t.c3_000, nmul s t.c3_001, nmul s t.c3_002,
      nmul s t.c3_003, nmul s t.c3_004, nmul s t.c3_011, nmul s t.c3_012,
      nmul s t.c3_013, nmul s t.c3_014, nmul s t.c3_022, nmul s t.c3_023,
      nmul s t.c3_024, nmul s t.c3_033, nmul s t.c3_034, nmul s t.c3_044,
      nmul s t.c3_111, nmul s t.c3_112, nmul s t.c3_113, nmul s t.c3_114,
      nmul s t.c3_122, nmul s t.c3_123, nmul s t.c3_124, nmul s t.c3_133,
      nmul s t.c3_134, nmul s t.c3_144, nmul s t.c3_222, nmul s t.c3_223,
      nmul s t.c3_224, nmul s t.c3_233, nmul s t.c3_234, nmul s t.c3_244,
      nmul s t.c3_333, nmul s t.c3_334, nmul s t.c3_344, nmul s t.c3_444,
      rmulHi (nabs s) t.rad + 56, true⟩ true
  else TM3_5.top

/-- Exact addition of `TM3_5`. -/
def TM3_5.add (a b : TM3_5) : TM3_5 :=
  if a.ok && b.ok then
    TM3_5.withCheck ⟨
      nadd a.c0 b.c0, nadd a.c1_0 b.c1_0, nadd a.c1_1 b.c1_1,
      nadd a.c1_2 b.c1_2, nadd a.c1_3 b.c1_3, nadd a.c1_4 b.c1_4,
      nadd a.c2_00 b.c2_00, nadd a.c2_01 b.c2_01, nadd a.c2_02 b.c2_02,
      nadd a.c2_03 b.c2_03, nadd a.c2_04 b.c2_04, nadd a.c2_11 b.c2_11,
      nadd a.c2_12 b.c2_12, nadd a.c2_13 b.c2_13, nadd a.c2_14 b.c2_14,
      nadd a.c2_22 b.c2_22, nadd a.c2_23 b.c2_23, nadd a.c2_24 b.c2_24,
      nadd a.c2_33 b.c2_33, nadd a.c2_34 b.c2_34, nadd a.c2_44 b.c2_44,
      nadd a.c3_000 b.c3_000, nadd a.c3_001 b.c3_001, nadd a.c3_002 b.c3_002,
      nadd a.c3_003 b.c3_003, nadd a.c3_004 b.c3_004, nadd a.c3_011 b.c3_011,
      nadd a.c3_012 b.c3_012, nadd a.c3_013 b.c3_013, nadd a.c3_014 b.c3_014,
      nadd a.c3_022 b.c3_022, nadd a.c3_023 b.c3_023, nadd a.c3_024 b.c3_024,
      nadd a.c3_033 b.c3_033, nadd a.c3_034 b.c3_034, nadd a.c3_044 b.c3_044,
      nadd a.c3_111 b.c3_111, nadd a.c3_112 b.c3_112, nadd a.c3_113 b.c3_113,
      nadd a.c3_114 b.c3_114, nadd a.c3_122 b.c3_122, nadd a.c3_123 b.c3_123,
      nadd a.c3_124 b.c3_124, nadd a.c3_133 b.c3_133, nadd a.c3_134 b.c3_134,
      nadd a.c3_144 b.c3_144, nadd a.c3_222 b.c3_222, nadd a.c3_223 b.c3_223,
      nadd a.c3_224 b.c3_224, nadd a.c3_233 b.c3_233, nadd a.c3_234 b.c3_234,
      nadd a.c3_244 b.c3_244, nadd a.c3_333 b.c3_333, nadd a.c3_334 b.c3_334,
      nadd a.c3_344 b.c3_344, nadd a.c3_444 b.c3_444,
      a.rad + b.rad, true⟩ true
  else TM3_5.top

/-- Exact subtraction of `TM3_5`. -/
def TM3_5.sub (a b : TM3_5) : TM3_5 :=
  if a.ok && b.ok then
    TM3_5.withCheck ⟨
      nsub a.c0 b.c0, nsub a.c1_0 b.c1_0, nsub a.c1_1 b.c1_1,
      nsub a.c1_2 b.c1_2, nsub a.c1_3 b.c1_3, nsub a.c1_4 b.c1_4,
      nsub a.c2_00 b.c2_00, nsub a.c2_01 b.c2_01, nsub a.c2_02 b.c2_02,
      nsub a.c2_03 b.c2_03, nsub a.c2_04 b.c2_04, nsub a.c2_11 b.c2_11,
      nsub a.c2_12 b.c2_12, nsub a.c2_13 b.c2_13, nsub a.c2_14 b.c2_14,
      nsub a.c2_22 b.c2_22, nsub a.c2_23 b.c2_23, nsub a.c2_24 b.c2_24,
      nsub a.c2_33 b.c2_33, nsub a.c2_34 b.c2_34, nsub a.c2_44 b.c2_44,
      nsub a.c3_000 b.c3_000, nsub a.c3_001 b.c3_001, nsub a.c3_002 b.c3_002,
      nsub a.c3_003 b.c3_003, nsub a.c3_004 b.c3_004, nsub a.c3_011 b.c3_011,
      nsub a.c3_012 b.c3_012, nsub a.c3_013 b.c3_013, nsub a.c3_014 b.c3_014,
      nsub a.c3_022 b.c3_022, nsub a.c3_023 b.c3_023, nsub a.c3_024 b.c3_024,
      nsub a.c3_033 b.c3_033, nsub a.c3_034 b.c3_034, nsub a.c3_044 b.c3_044,
      nsub a.c3_111 b.c3_111, nsub a.c3_112 b.c3_112, nsub a.c3_113 b.c3_113,
      nsub a.c3_114 b.c3_114, nsub a.c3_122 b.c3_122, nsub a.c3_123 b.c3_123,
      nsub a.c3_124 b.c3_124, nsub a.c3_133 b.c3_133, nsub a.c3_134 b.c3_134,
      nsub a.c3_144 b.c3_144, nsub a.c3_222 b.c3_222, nsub a.c3_223 b.c3_223,
      nsub a.c3_224 b.c3_224, nsub a.c3_233 b.c3_233, nsub a.c3_234 b.c3_234,
      nsub a.c3_244 b.c3_244, nsub a.c3_333 b.c3_333, nsub a.c3_334 b.c3_334,
      nsub a.c3_344 b.c3_344, nsub a.c3_444 b.c3_444,
      a.rad + b.rad, true⟩ true
  else TM3_5.top

/-- Multiplication of `TM3_5` (`286` scalar `nmul`s + degree 4–6 tail). -/
def TM3_5.mul (a b : TM3_5) : TM3_5 :=
  if a.ok && b.ok then
    let m1a := a.mag1; let m2a := a.mag2; let m3a := a.mag3
    let ma := a.mag0 + m1a + m2a + m3a
    let m1b := b.mag1; let m2b := b.mag2; let m3b := b.mag3
    let mb := b.mag0 + m1b + m2b + m3b
    let tail := rmulHi m1a m3b + rmulHi m3a m1b + rmulHi m2a m2b +
      rmulHi m2a m3b + rmulHi m3a m2b + rmulHi m3a m3b
    let rem := rmulHi ma b.rad + rmulHi mb a.rad + rmulHi a.rad b.rad
    TM3_5.withCheck ⟨
      nmul a.c0 b.c0,
      madd2 a.c0 b.c1_0 a.c1_0 b.c0,
      madd2 a.c0 b.c1_1 a.c1_1 b.c0,
      madd2 a.c0 b.c1_2 a.c1_2 b.c0,
      madd2 a.c0 b.c1_3 a.c1_3 b.c0,
      madd2 a.c0 b.c1_4 a.c1_4 b.c0,
      madd3 a.c0 b.c2_00 a.c1_0 b.c1_0 a.c2_00 b.c0,
      madd4 a.c0 b.c2_01 a.c1_0 b.c1_1 a.c1_1 b.c1_0 a.c2_01 b.c0,
      madd4 a.c0 b.c2_02 a.c1_0 b.c1_2 a.c1_2 b.c1_0 a.c2_02 b.c0,
      madd4 a.c0 b.c2_03 a.c1_0 b.c1_3 a.c1_3 b.c1_0 a.c2_03 b.c0,
      madd4 a.c0 b.c2_04 a.c1_0 b.c1_4 a.c1_4 b.c1_0 a.c2_04 b.c0,
      madd3 a.c0 b.c2_11 a.c1_1 b.c1_1 a.c2_11 b.c0,
      madd4 a.c0 b.c2_12 a.c1_1 b.c1_2 a.c1_2 b.c1_1 a.c2_12 b.c0,
      madd4 a.c0 b.c2_13 a.c1_1 b.c1_3 a.c1_3 b.c1_1 a.c2_13 b.c0,
      madd4 a.c0 b.c2_14 a.c1_1 b.c1_4 a.c1_4 b.c1_1 a.c2_14 b.c0,
      madd3 a.c0 b.c2_22 a.c1_2 b.c1_2 a.c2_22 b.c0,
      madd4 a.c0 b.c2_23 a.c1_2 b.c1_3 a.c1_3 b.c1_2 a.c2_23 b.c0,
      madd4 a.c0 b.c2_24 a.c1_2 b.c1_4 a.c1_4 b.c1_2 a.c2_24 b.c0,
      madd3 a.c0 b.c2_33 a.c1_3 b.c1_3 a.c2_33 b.c0,
      madd4 a.c0 b.c2_34 a.c1_3 b.c1_4 a.c1_4 b.c1_3 a.c2_34 b.c0,
      madd3 a.c0 b.c2_44 a.c1_4 b.c1_4 a.c2_44 b.c0,
      madd4 a.c0 b.c3_000 a.c1_0 b.c2_00 a.c2_00 b.c1_0 a.c3_000 b.c0,
      madd6 a.c0 b.c3_001 a.c1_0 b.c2_01 a.c1_1 b.c2_00
        a.c2_00 b.c1_1 a.c2_01 b.c1_0 a.c3_001 b.c0,
      madd6 a.c0 b.c3_002 a.c1_0 b.c2_02 a.c1_2 b.c2_00
        a.c2_00 b.c1_2 a.c2_02 b.c1_0 a.c3_002 b.c0,
      madd6 a.c0 b.c3_003 a.c1_0 b.c2_03 a.c1_3 b.c2_00
        a.c2_00 b.c1_3 a.c2_03 b.c1_0 a.c3_003 b.c0,
      madd6 a.c0 b.c3_004 a.c1_0 b.c2_04 a.c1_4 b.c2_00
        a.c2_00 b.c1_4 a.c2_04 b.c1_0 a.c3_004 b.c0,
      madd6 a.c0 b.c3_011 a.c1_0 b.c2_11 a.c1_1 b.c2_01
        a.c2_01 b.c1_1 a.c2_11 b.c1_0 a.c3_011 b.c0,
      madd8 a.c0 b.c3_012 a.c1_0 b.c2_12 a.c1_1 b.c2_02 a.c1_2 b.c2_01
        a.c2_01 b.c1_2 a.c2_02 b.c1_1 a.c2_12 b.c1_0 a.c3_012 b.c0,
      madd8 a.c0 b.c3_013 a.c1_0 b.c2_13 a.c1_1 b.c2_03 a.c1_3 b.c2_01
        a.c2_01 b.c1_3 a.c2_03 b.c1_1 a.c2_13 b.c1_0 a.c3_013 b.c0,
      madd8 a.c0 b.c3_014 a.c1_0 b.c2_14 a.c1_1 b.c2_04 a.c1_4 b.c2_01
        a.c2_01 b.c1_4 a.c2_04 b.c1_1 a.c2_14 b.c1_0 a.c3_014 b.c0,
      madd6 a.c0 b.c3_022 a.c1_0 b.c2_22 a.c1_2 b.c2_02
        a.c2_02 b.c1_2 a.c2_22 b.c1_0 a.c3_022 b.c0,
      madd8 a.c0 b.c3_023 a.c1_0 b.c2_23 a.c1_2 b.c2_03 a.c1_3 b.c2_02
        a.c2_02 b.c1_3 a.c2_03 b.c1_2 a.c2_23 b.c1_0 a.c3_023 b.c0,
      madd8 a.c0 b.c3_024 a.c1_0 b.c2_24 a.c1_2 b.c2_04 a.c1_4 b.c2_02
        a.c2_02 b.c1_4 a.c2_04 b.c1_2 a.c2_24 b.c1_0 a.c3_024 b.c0,
      madd6 a.c0 b.c3_033 a.c1_0 b.c2_33 a.c1_3 b.c2_03
        a.c2_03 b.c1_3 a.c2_33 b.c1_0 a.c3_033 b.c0,
      madd8 a.c0 b.c3_034 a.c1_0 b.c2_34 a.c1_3 b.c2_04 a.c1_4 b.c2_03
        a.c2_03 b.c1_4 a.c2_04 b.c1_3 a.c2_34 b.c1_0 a.c3_034 b.c0,
      madd6 a.c0 b.c3_044 a.c1_0 b.c2_44 a.c1_4 b.c2_04
        a.c2_04 b.c1_4 a.c2_44 b.c1_0 a.c3_044 b.c0,
      madd4 a.c0 b.c3_111 a.c1_1 b.c2_11 a.c2_11 b.c1_1 a.c3_111 b.c0,
      madd6 a.c0 b.c3_112 a.c1_1 b.c2_12 a.c1_2 b.c2_11
        a.c2_11 b.c1_2 a.c2_12 b.c1_1 a.c3_112 b.c0,
      madd6 a.c0 b.c3_113 a.c1_1 b.c2_13 a.c1_3 b.c2_11
        a.c2_11 b.c1_3 a.c2_13 b.c1_1 a.c3_113 b.c0,
      madd6 a.c0 b.c3_114 a.c1_1 b.c2_14 a.c1_4 b.c2_11
        a.c2_11 b.c1_4 a.c2_14 b.c1_1 a.c3_114 b.c0,
      madd6 a.c0 b.c3_122 a.c1_1 b.c2_22 a.c1_2 b.c2_12
        a.c2_12 b.c1_2 a.c2_22 b.c1_1 a.c3_122 b.c0,
      madd8 a.c0 b.c3_123 a.c1_1 b.c2_23 a.c1_2 b.c2_13 a.c1_3 b.c2_12
        a.c2_12 b.c1_3 a.c2_13 b.c1_2 a.c2_23 b.c1_1 a.c3_123 b.c0,
      madd8 a.c0 b.c3_124 a.c1_1 b.c2_24 a.c1_2 b.c2_14 a.c1_4 b.c2_12
        a.c2_12 b.c1_4 a.c2_14 b.c1_2 a.c2_24 b.c1_1 a.c3_124 b.c0,
      madd6 a.c0 b.c3_133 a.c1_1 b.c2_33 a.c1_3 b.c2_13
        a.c2_13 b.c1_3 a.c2_33 b.c1_1 a.c3_133 b.c0,
      madd8 a.c0 b.c3_134 a.c1_1 b.c2_34 a.c1_3 b.c2_14 a.c1_4 b.c2_13
        a.c2_13 b.c1_4 a.c2_14 b.c1_3 a.c2_34 b.c1_1 a.c3_134 b.c0,
      madd6 a.c0 b.c3_144 a.c1_1 b.c2_44 a.c1_4 b.c2_14
        a.c2_14 b.c1_4 a.c2_44 b.c1_1 a.c3_144 b.c0,
      madd4 a.c0 b.c3_222 a.c1_2 b.c2_22 a.c2_22 b.c1_2 a.c3_222 b.c0,
      madd6 a.c0 b.c3_223 a.c1_2 b.c2_23 a.c1_3 b.c2_22
        a.c2_22 b.c1_3 a.c2_23 b.c1_2 a.c3_223 b.c0,
      madd6 a.c0 b.c3_224 a.c1_2 b.c2_24 a.c1_4 b.c2_22
        a.c2_22 b.c1_4 a.c2_24 b.c1_2 a.c3_224 b.c0,
      madd6 a.c0 b.c3_233 a.c1_2 b.c2_33 a.c1_3 b.c2_23
        a.c2_23 b.c1_3 a.c2_33 b.c1_2 a.c3_233 b.c0,
      madd8 a.c0 b.c3_234 a.c1_2 b.c2_34 a.c1_3 b.c2_24 a.c1_4 b.c2_23
        a.c2_23 b.c1_4 a.c2_24 b.c1_3 a.c2_34 b.c1_2 a.c3_234 b.c0,
      madd6 a.c0 b.c3_244 a.c1_2 b.c2_44 a.c1_4 b.c2_24
        a.c2_24 b.c1_4 a.c2_44 b.c1_2 a.c3_244 b.c0,
      madd4 a.c0 b.c3_333 a.c1_3 b.c2_33 a.c2_33 b.c1_3 a.c3_333 b.c0,
      madd6 a.c0 b.c3_334 a.c1_3 b.c2_34 a.c1_4 b.c2_33
        a.c2_33 b.c1_4 a.c2_34 b.c1_3 a.c3_334 b.c0,
      madd6 a.c0 b.c3_344 a.c1_3 b.c2_44 a.c1_4 b.c2_34
        a.c2_34 b.c1_4 a.c2_44 b.c1_3 a.c3_344 b.c0,
      madd4 a.c0 b.c3_444 a.c1_4 b.c2_44 a.c2_44 b.c1_4 a.c3_444 b.c0,
      tail + rem + 286, true⟩ true
  else TM3_5.top

/-- Dedicated symmetric squaring of `TM3_5` (`146` scalar `nmul`s, 2× faster than `mul`). -/
def TM3_5.sq (a : TM3_5) : TM3_5 :=
  if a.ok then
    let m1 := a.mag1; let m2 := a.mag2; let m3 := a.mag3
    let ma := a.mag0 + m1 + m2 + m3
    let tail := 2 * rmulHi m1 m3 + rmulHi m2 m2 + 2 * rmulHi m2 m3 + rmulHi m3 m3
    let rem := 2 * rmulHi ma a.rad + rmulHi a.rad a.rad
    TM3_5.withCheck ⟨
      nmul a.c0 a.c0,
      smul2 a.c0 a.c1_0,
      smul2 a.c0 a.c1_1,
      smul2 a.c0 a.c1_2,
      smul2 a.c0 a.c1_3,
      smul2 a.c0 a.c1_4,
      nadd (smul2 a.c0 a.c2_00) (nmul a.c1_0 a.c1_0),
      nadd (smul2 a.c0 a.c2_01) (smul2 a.c1_0 a.c1_1),
      nadd (smul2 a.c0 a.c2_02) (smul2 a.c1_0 a.c1_2),
      nadd (smul2 a.c0 a.c2_03) (smul2 a.c1_0 a.c1_3),
      nadd (smul2 a.c0 a.c2_04) (smul2 a.c1_0 a.c1_4),
      nadd (smul2 a.c0 a.c2_11) (nmul a.c1_1 a.c1_1),
      nadd (smul2 a.c0 a.c2_12) (smul2 a.c1_1 a.c1_2),
      nadd (smul2 a.c0 a.c2_13) (smul2 a.c1_1 a.c1_3),
      nadd (smul2 a.c0 a.c2_14) (smul2 a.c1_1 a.c1_4),
      nadd (smul2 a.c0 a.c2_22) (nmul a.c1_2 a.c1_2),
      nadd (smul2 a.c0 a.c2_23) (smul2 a.c1_2 a.c1_3),
      nadd (smul2 a.c0 a.c2_24) (smul2 a.c1_2 a.c1_4),
      nadd (smul2 a.c0 a.c2_33) (nmul a.c1_3 a.c1_3),
      nadd (smul2 a.c0 a.c2_34) (smul2 a.c1_3 a.c1_4),
      nadd (smul2 a.c0 a.c2_44) (nmul a.c1_4 a.c1_4),
      nadd (smul2 a.c0 a.c3_000) (smul2 a.c1_0 a.c2_00),
      sq3_3 a.c0 a.c3_001 a.c1_0 a.c2_01 a.c2_00 a.c1_1,
      sq3_3 a.c0 a.c3_002 a.c1_0 a.c2_02 a.c2_00 a.c1_2,
      sq3_3 a.c0 a.c3_003 a.c1_0 a.c2_03 a.c2_00 a.c1_3,
      sq3_3 a.c0 a.c3_004 a.c1_0 a.c2_04 a.c2_00 a.c1_4,
      sq3_3 a.c0 a.c3_011 a.c1_0 a.c2_11 a.c2_01 a.c1_1,
      sq3_4 a.c0 a.c3_012 a.c1_0 a.c2_12 a.c2_02 a.c1_1 a.c2_01 a.c1_2,
      sq3_4 a.c0 a.c3_013 a.c1_0 a.c2_13 a.c2_03 a.c1_1 a.c2_01 a.c1_3,
      sq3_4 a.c0 a.c3_014 a.c1_0 a.c2_14 a.c2_04 a.c1_1 a.c2_01 a.c1_4,
      sq3_3 a.c0 a.c3_022 a.c1_0 a.c2_22 a.c2_02 a.c1_2,
      sq3_4 a.c0 a.c3_023 a.c1_0 a.c2_23 a.c2_03 a.c1_2 a.c2_02 a.c1_3,
      sq3_4 a.c0 a.c3_024 a.c1_0 a.c2_24 a.c2_04 a.c1_2 a.c2_02 a.c1_4,
      sq3_3 a.c0 a.c3_033 a.c1_0 a.c2_33 a.c2_03 a.c1_3,
      sq3_4 a.c0 a.c3_034 a.c1_0 a.c2_34 a.c2_04 a.c1_3 a.c2_03 a.c1_4,
      sq3_3 a.c0 a.c3_044 a.c1_0 a.c2_44 a.c2_04 a.c1_4,
      nadd (smul2 a.c0 a.c3_111) (smul2 a.c1_1 a.c2_11),
      sq3_3 a.c0 a.c3_112 a.c1_1 a.c2_12 a.c2_11 a.c1_2,
      sq3_3 a.c0 a.c3_113 a.c1_1 a.c2_13 a.c2_11 a.c1_3,
      sq3_3 a.c0 a.c3_114 a.c1_1 a.c2_14 a.c2_11 a.c1_4,
      sq3_3 a.c0 a.c3_122 a.c1_1 a.c2_22 a.c2_12 a.c1_2,
      sq3_4 a.c0 a.c3_123 a.c1_1 a.c2_23 a.c2_13 a.c1_2 a.c2_12 a.c1_3,
      sq3_4 a.c0 a.c3_124 a.c1_1 a.c2_24 a.c2_14 a.c1_2 a.c2_12 a.c1_4,
      sq3_3 a.c0 a.c3_133 a.c1_1 a.c2_33 a.c2_13 a.c1_3,
      sq3_4 a.c0 a.c3_134 a.c1_1 a.c2_34 a.c2_14 a.c1_3 a.c2_13 a.c1_4,
      sq3_3 a.c0 a.c3_144 a.c1_1 a.c2_44 a.c2_14 a.c1_4,
      nadd (smul2 a.c0 a.c3_222) (smul2 a.c1_2 a.c2_22),
      sq3_3 a.c0 a.c3_223 a.c1_2 a.c2_23 a.c2_22 a.c1_3,
      sq3_3 a.c0 a.c3_224 a.c1_2 a.c2_24 a.c2_22 a.c1_4,
      sq3_3 a.c0 a.c3_233 a.c1_2 a.c2_33 a.c2_23 a.c1_3,
      sq3_4 a.c0 a.c3_234 a.c1_2 a.c2_34 a.c2_24 a.c1_3 a.c2_23 a.c1_4,
      sq3_3 a.c0 a.c3_244 a.c1_2 a.c2_44 a.c2_24 a.c1_4,
      nadd (smul2 a.c0 a.c3_333) (smul2 a.c1_3 a.c2_33),
      sq3_3 a.c0 a.c3_334 a.c1_3 a.c2_34 a.c2_33 a.c1_4,
      sq3_3 a.c0 a.c3_344 a.c1_3 a.c2_44 a.c2_34 a.c1_4,
      nadd (smul2 a.c0 a.c3_444) (smul2 a.c1_4 a.c2_44),
      tail + rem + 286, true⟩ true
  else TM3_5.top

/-- Generic degree-3 Taylor composition:
`c0 + c1*(t - m) + c2*(t - m)^2 + c3*(t - m)^3 + rem`. -/
def TM3_5.compT3 (t : TM3_5) (m : Nat) (c0 c1 c2 c3 rem : MIv) : TM3_5 :=
  let d := t.sub (TM3_5.const m)
  let d2 := d.sq
  let d3 := d2.mul d
  ((((TM3_5.fromIv c0).add ((TM3_5.fromIv c1).mul d)).add
    ((TM3_5.fromIv c2).mul d2)).add ((TM3_5.fromIv c3).mul d3)).add (TM3_5.fromIv rem)

/-- Interval evaluation of `invT3 m x`. -/
@[inline] def invT3Iv (im1 im2 im3 im4 mIv xIv : MIv) : MIv :=
  let d := xIv.sub mIv
  let d2 := d.sq
  let d3 := d2.mul d
  ((im1.sub (d.mul im2)).add (d2.mul im3)).sub (d3.mul im4)

/-- Exact monotone endpoint `TM3_5` reciprocal `t⁻¹`. -/
def TM3_5.inv (t : TM3_5) : TM3_5 :=
  let I := t.bound
  if t.ok && I.ok && (BIAS + 1).ble I.lo && I.lo.ble t.c0 && t.c0.ble I.hi then
    let mIv := MIv.const t.c0
    let aIv := MIv.const I.lo
    let bIv := MIv.const I.hi
    let im1 := mIv.inv
    let im2 := im1.sq
    let im3 := im2.mul im1
    let im4 := im2.sq
    let ra := aIv.inv.sub (invT3Iv im1 im2 im3 im4 mIv aIv)
    let rb := bIv.inv.sub (invT3Iv im1 im2 im3 im4 mIv bIv)
    let rem := (MIv.const ZERO).join (ra.join rb)
    t.compT3 t.c0 im1 im2.neg im3 im4.neg rem
  else TM3_5.top

/-- Interval evaluation of `invCubeT3 m x`. -/
@[inline] def invCubeT3Iv (c0 c1 c2 c3 mIv xIv : MIv) : MIv :=
  let d := xIv.sub mIv
  let d2 := d.sq
  let d3 := d2.mul d
  ((c0.add (c1.mul d)).add (c2.mul d2)).add (c3.mul d3)

/-- Exact monotone endpoint `TM3_5` inverse cube `(t⁻¹)^3`. -/
def TM3_5.invCube (t : TM3_5) : TM3_5 :=
  let I := t.bound
  if t.ok && I.ok && (BIAS + 1).ble I.lo && I.lo.ble t.c0 && t.c0.ble I.hi then
    let mIv := MIv.const t.c0
    let aIv := MIv.const I.lo
    let bIv := MIv.const I.hi
    let im1 := mIv.inv
    let im3 := mIv.invCube
    let im4 := im3.mul im1
    let im5 := im4.mul im1
    let im6 := im3.sq
    let c1 := ((MIv.const (BIAS + 3 * SCALE)).mul im4).neg
    let c2 := (MIv.const (BIAS + 6 * SCALE)).mul im5
    let c3 := ((MIv.const (BIAS + 10 * SCALE)).mul im6).neg
    let ra := aIv.invCube.sub (invCubeT3Iv im3 c1 c2 c3 mIv aIv)
    let rb := bIv.invCube.sub (invCubeT3Iv im3 c1 c2 c3 mIv bIv)
    let rem := (MIv.const ZERO).join (ra.join rb)
    t.compT3 t.c0 im3 c1 c2 c3 rem
  else TM3_5.top

/-- Interval evaluation of `sqrtT3 m x`. -/
@[inline] def sqrtT3Iv (c0 c1 c2 c3 mIv xIv : MIv) : MIv :=
  let d := xIv.sub mIv
  let d2 := d.sq
  let d3 := d2.mul d
  ((c0.add (c1.mul d)).add (c2.mul d2)).add (c3.mul d3)

/-- Exact monotone endpoint `TM3_5` square root `√t` (valid down to `a = 0`). -/
def TM3_5.sqrtExact (t : TM3_5) : TM3_5 :=
  let I := t.bound
  if t.ok && I.ok && (BIAS + 1).ble I.hi then
    let a := if BIAS.ble I.lo then I.lo else BIAS
    let b := I.hi
    let m := if (BIAS + 1).ble t.c0 && a.ble t.c0 && t.c0.ble b then t.c0
             else (a + b + 1) >>> 1
    if (BIAS + 1).ble m && a.ble m && m.ble b then
      let mIv := MIv.const m
      let aIv := MIv.const a
      let bIv := MIv.const b
      let sm := mIv.sqrt
      let c1 := ((MIv.const (BIAS + 2 * SCALE)).mul sm).inv
      let c2 := (((MIv.const (BIAS + 8 * SCALE)).mul sm).mul mIv).inv.neg
      let c3 := (((MIv.const (BIAS + 16 * SCALE)).mul sm).mul mIv.sq).inv
      let ra := aIv.sqrt.sub (sqrtT3Iv sm c1 c2 c3 mIv aIv)
      let rb := bIv.sqrt.sub (sqrtT3Iv sm c1 c2 c3 mIv bIv)
      let rem := (ra.join rb).join (MIv.const ZERO)
      t.compT3 m sm c1 c2 c3 rem
    else TM3_5.top
  else TM3_5.top

/-- Swap coordinate `0` and coordinate `ax` in `TM3_5` (pure field permutation, 0 cost). -/
def TM3_5.swapAxis (t : TM3_5) (ax : Fin 5) : TM3_5 :=
  match ax with
  | ⟨0, _⟩ => t
  | ⟨1, _⟩ => ⟨
      t.c0, t.c1_1, t.c1_0, t.c1_2, t.c1_3, t.c1_4,
      t.c2_11, t.c2_01, t.c2_12, t.c2_13, t.c2_14, t.c2_00,
      t.c2_02, t.c2_03, t.c2_04, t.c2_22, t.c2_23, t.c2_24,
      t.c2_33, t.c2_34, t.c2_44, t.c3_111, t.c3_011, t.c3_112,
      t.c3_113, t.c3_114, t.c3_001, t.c3_012, t.c3_013, t.c3_014,
      t.c3_122, t.c3_123, t.c3_124, t.c3_133, t.c3_134, t.c3_144,
      t.c3_000, t.c3_002, t.c3_003, t.c3_004, t.c3_022, t.c3_023,
      t.c3_024, t.c3_033, t.c3_034, t.c3_044, t.c3_222, t.c3_223,
      t.c3_224, t.c3_233, t.c3_234, t.c3_244, t.c3_333, t.c3_334,
      t.c3_344, t.c3_444,
      t.rad, t.ok⟩
  | ⟨2, _⟩ => ⟨
      t.c0, t.c1_2, t.c1_1, t.c1_0, t.c1_3, t.c1_4,
      t.c2_22, t.c2_12, t.c2_02, t.c2_23, t.c2_24, t.c2_11,
      t.c2_01, t.c2_13, t.c2_14, t.c2_00, t.c2_03, t.c2_04,
      t.c2_33, t.c2_34, t.c2_44, t.c3_222, t.c3_122, t.c3_022,
      t.c3_223, t.c3_224, t.c3_112, t.c3_012, t.c3_123, t.c3_124,
      t.c3_002, t.c3_023, t.c3_024, t.c3_233, t.c3_234, t.c3_244,
      t.c3_111, t.c3_011, t.c3_113, t.c3_114, t.c3_001, t.c3_013,
      t.c3_014, t.c3_133, t.c3_134, t.c3_144, t.c3_000, t.c3_003,
      t.c3_004, t.c3_033, t.c3_034, t.c3_044, t.c3_333, t.c3_334,
      t.c3_344, t.c3_444,
      t.rad, t.ok⟩
  | ⟨3, _⟩ => ⟨
      t.c0, t.c1_3, t.c1_1, t.c1_2, t.c1_0, t.c1_4,
      t.c2_33, t.c2_13, t.c2_23, t.c2_03, t.c2_34, t.c2_11,
      t.c2_12, t.c2_01, t.c2_14, t.c2_22, t.c2_02, t.c2_24,
      t.c2_00, t.c2_04, t.c2_44, t.c3_333, t.c3_133, t.c3_233,
      t.c3_033, t.c3_334, t.c3_113, t.c3_123, t.c3_013, t.c3_134,
      t.c3_223, t.c3_023, t.c3_234, t.c3_003, t.c3_034, t.c3_344,
      t.c3_111, t.c3_112, t.c3_011, t.c3_114, t.c3_122, t.c3_012,
      t.c3_124, t.c3_001, t.c3_014, t.c3_144, t.c3_222, t.c3_022,
      t.c3_224, t.c3_002, t.c3_024, t.c3_244, t.c3_000, t.c3_004,
      t.c3_044, t.c3_444,
      t.rad, t.ok⟩
  | ⟨4, _⟩ => ⟨
      t.c0, t.c1_4, t.c1_1, t.c1_2, t.c1_3, t.c1_0,
      t.c2_44, t.c2_14, t.c2_24, t.c2_34, t.c2_04, t.c2_11,
      t.c2_12, t.c2_13, t.c2_01, t.c2_22, t.c2_23, t.c2_02,
      t.c2_33, t.c2_03, t.c2_00, t.c3_444, t.c3_144, t.c3_244,
      t.c3_344, t.c3_044, t.c3_114, t.c3_124, t.c3_134, t.c3_014,
      t.c3_224, t.c3_234, t.c3_024, t.c3_334, t.c3_034, t.c3_004,
      t.c3_111, t.c3_112, t.c3_113, t.c3_011, t.c3_122, t.c3_123,
      t.c3_012, t.c3_133, t.c3_013, t.c3_001, t.c3_222, t.c3_223,
      t.c3_022, t.c3_233, t.c3_023, t.c3_002, t.c3_333, t.c3_033,
      t.c3_003, t.c3_000,
      t.rad, t.ok⟩

/-- Zero-multiplication dyadic half-box restriction on axis `0`: `z₀ = (w₀ ± 1) / 2`.
Uses only bit-shifts (`nshr`) and additions (`nadd`), with total error `≤ 51 ULP`. -/
def TM3_5.restrictHalf0 (t : TM3_5) (right : Bool) : TM3_5 :=
  if t.ok then
    TM3_5.withCheck ⟨
      nadd (nadd (nadd (t.c0) (nsign right (nshr t.c1_0 1))) (nshr t.c2_00 2)) (nsign right 
         (nshr t.c3_000 3)),
      nadd (nadd (nshr t.c1_0 1) (nsign right (nshr t.c2_00 1))) (nthreeEighths t.c3_000),
      nadd (nadd (t.c1_1) (nsign right (nshr t.c2_01 1))) (nshr t.c3_001 2),
      nadd (nadd (t.c1_2) (nsign right (nshr t.c2_02 1))) (nshr t.c3_002 2),
      nadd (nadd (t.c1_3) (nsign right (nshr t.c2_03 1))) (nshr t.c3_003 2),
      nadd (nadd (t.c1_4) (nsign right (nshr t.c2_04 1))) (nshr t.c3_004 2),
      nadd (nshr t.c2_00 2) (nsign right (nthreeEighths t.c3_000)),
      nadd (nshr t.c2_01 1) (nsign right (nshr t.c3_001 1)),
      nadd (nshr t.c2_02 1) (nsign right (nshr t.c3_002 1)),
      nadd (nshr t.c2_03 1) (nsign right (nshr t.c3_003 1)),
      nadd (nshr t.c2_04 1) (nsign right (nshr t.c3_004 1)),
      nadd (t.c2_11) (nsign right (nshr t.c3_011 1)),
      nadd (t.c2_12) (nsign right (nshr t.c3_012 1)),
      nadd (t.c2_13) (nsign right (nshr t.c3_013 1)),
      nadd (t.c2_14) (nsign right (nshr t.c3_014 1)),
      nadd (t.c2_22) (nsign right (nshr t.c3_022 1)),
      nadd (t.c2_23) (nsign right (nshr t.c3_023 1)),
      nadd (t.c2_24) (nsign right (nshr t.c3_024 1)),
      nadd (t.c2_33) (nsign right (nshr t.c3_033 1)),
      nadd (t.c2_34) (nsign right (nshr t.c3_034 1)),
      nadd (t.c2_44) (nsign right (nshr t.c3_044 1)),
      nshr t.c3_000 3,
      nshr t.c3_001 2,
      nshr t.c3_002 2,
      nshr t.c3_003 2,
      nshr t.c3_004 2,
      nshr t.c3_011 1,
      nshr t.c3_012 1,
      nshr t.c3_013 1,
      nshr t.c3_014 1,
      nshr t.c3_022 1,
      nshr t.c3_023 1,
      nshr t.c3_024 1,
      nshr t.c3_033 1,
      nshr t.c3_034 1,
      nshr t.c3_044 1,
      t.c3_111,
      t.c3_112,
      t.c3_113,
      t.c3_114,
      t.c3_122,
      t.c3_123,
      t.c3_124,
      t.c3_133,
      t.c3_134,
      t.c3_144,
      t.c3_222,
      t.c3_223,
      t.c3_224,
      t.c3_233,
      t.c3_234,
      t.c3_244,
      t.c3_333,
      t.c3_334,
      t.c3_344,
      t.c3_444,
      t.rad + 51, true⟩ true
  else TM3_5.top

/-- Zero-multiplication dyadic half-box restriction on any axis `ax : Fin 5`. -/
@[inline] def TM3_5.restrictHalf (t : TM3_5) (ax : Fin 5) (right : Bool) : TM3_5 :=
  ((t.swapAxis ax).restrictHalf0 right).swapAxis ax

/-- Coordinate substitution for restricting axis `ax` to left (`-1`) or right (`+1`) half. -/
noncomputable def halfSub (ax : Fin 5) (right : Bool) (w : Fin 5 → ℝ) : Fin 5 → ℝ :=
  fun i => if i = ax then (w ax + (if right then 1 else -1)) / 2 else w i

/-! #### Soundness Theorems for `TM3_5` -/

private lemma TM3_5.allInRange_split {t : TM3_5} (h : t.allInRange = true) :
    t.allInRange0 = true ∧ t.allInRange1 = true ∧ t.allInRange2 = true ∧ t.allInRange3 = true := by
  unfold TM3_5.allInRange at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private lemma TM3_5.range1_unpack {t : TM3_5} (h : t.allInRange1 = true) :
    inRange t.c1_0 = true ∧ inRange t.c1_1 = true ∧ inRange t.c1_2 = true ∧
    inRange t.c1_3 = true ∧ inRange t.c1_4 = true := by
  unfold TM3_5.allInRange1 at h; simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private lemma TM3_5.range2_0_unpack {t : TM3_5} (h : t.allInRange2 = true) :
    inRange t.c2_00 = true ∧ inRange t.c2_01 = true ∧ inRange t.c2_02 = true ∧
    inRange t.c2_03 = true ∧ inRange t.c2_04 = true := by
  unfold TM3_5.allInRange2 TM3_5.allInRange2_0 at h; simp only [Bool.and_eq_true] at h
  have h' := h.1.1
  exact ⟨h'.1.1.1.1, h'.1.1.1.2, h'.1.1.2, h'.1.2, h'.2⟩

private lemma TM3_5.range2_1_unpack {t : TM3_5} (h : t.allInRange2 = true) :
    inRange t.c2_11 = true ∧ inRange t.c2_12 = true ∧ inRange t.c2_13 = true ∧
    inRange t.c2_14 = true ∧ inRange t.c2_22 = true := by
  unfold TM3_5.allInRange2 TM3_5.allInRange2_1 at h; simp only [Bool.and_eq_true] at h
  have h' := h.1.2
  exact ⟨h'.1.1.1.1, h'.1.1.1.2, h'.1.1.2, h'.1.2, h'.2⟩

private lemma TM3_5.range2_2_unpack {t : TM3_5} (h : t.allInRange2 = true) :
    inRange t.c2_23 = true ∧ inRange t.c2_24 = true ∧ inRange t.c2_33 = true ∧
    inRange t.c2_34 = true ∧ inRange t.c2_44 = true := by
  unfold TM3_5.allInRange2 TM3_5.allInRange2_2 at h; simp only [Bool.and_eq_true] at h
  have h' := h.2
  exact ⟨h'.1.1.1.1, h'.1.1.1.2, h'.1.1.2, h'.1.2, h'.2⟩

private lemma TM3_5.range3_0_unpack {t : TM3_5} (h : t.allInRange3 = true) :
    inRange t.c3_000 = true ∧ inRange t.c3_001 = true ∧ inRange t.c3_002 = true ∧
    inRange t.c3_003 = true ∧ inRange t.c3_004 = true := by
  unfold TM3_5.allInRange3 TM3_5.allInRange3_0 at h; simp only [Bool.and_eq_true] at h
  have h' := h.1.1.1.1.1.1
  exact ⟨h'.1.1.1.1, h'.1.1.1.2, h'.1.1.2, h'.1.2, h'.2⟩

private lemma TM3_5.range3_1_unpack {t : TM3_5} (h : t.allInRange3 = true) :
    inRange t.c3_011 = true ∧ inRange t.c3_012 = true ∧ inRange t.c3_013 = true ∧
    inRange t.c3_014 = true ∧ inRange t.c3_022 = true := by
  unfold TM3_5.allInRange3 TM3_5.allInRange3_1 at h; simp only [Bool.and_eq_true] at h
  have h' := h.1.1.1.1.1.2
  exact ⟨h'.1.1.1.1, h'.1.1.1.2, h'.1.1.2, h'.1.2, h'.2⟩

private lemma TM3_5.range3_2_unpack {t : TM3_5} (h : t.allInRange3 = true) :
    inRange t.c3_023 = true ∧ inRange t.c3_024 = true ∧ inRange t.c3_033 = true ∧
    inRange t.c3_034 = true ∧ inRange t.c3_044 = true := by
  unfold TM3_5.allInRange3 TM3_5.allInRange3_2 at h; simp only [Bool.and_eq_true] at h
  have h' := h.1.1.1.1.2
  exact ⟨h'.1.1.1.1, h'.1.1.1.2, h'.1.1.2, h'.1.2, h'.2⟩

private lemma TM3_5.range3_3_unpack {t : TM3_5} (h : t.allInRange3 = true) :
    inRange t.c3_111 = true ∧ inRange t.c3_112 = true ∧ inRange t.c3_113 = true ∧
    inRange t.c3_114 = true ∧ inRange t.c3_122 = true := by
  unfold TM3_5.allInRange3 TM3_5.allInRange3_3 at h; simp only [Bool.and_eq_true] at h
  have h' := h.1.1.1.2
  exact ⟨h'.1.1.1.1, h'.1.1.1.2, h'.1.1.2, h'.1.2, h'.2⟩

private lemma TM3_5.range3_4_unpack {t : TM3_5} (h : t.allInRange3 = true) :
    inRange t.c3_123 = true ∧ inRange t.c3_124 = true ∧ inRange t.c3_133 = true ∧
    inRange t.c3_134 = true ∧ inRange t.c3_144 = true := by
  unfold TM3_5.allInRange3 TM3_5.allInRange3_4 at h; simp only [Bool.and_eq_true] at h
  have h' := h.1.1.2
  exact ⟨h'.1.1.1.1, h'.1.1.1.2, h'.1.1.2, h'.1.2, h'.2⟩

private lemma TM3_5.range3_5_unpack {t : TM3_5} (h : t.allInRange3 = true) :
    inRange t.c3_222 = true ∧ inRange t.c3_223 = true ∧ inRange t.c3_224 = true ∧
    inRange t.c3_233 = true ∧ inRange t.c3_234 = true := by
  unfold TM3_5.allInRange3 TM3_5.allInRange3_5 at h; simp only [Bool.and_eq_true] at h
  have h' := h.1.2
  exact ⟨h'.1.1.1.1, h'.1.1.1.2, h'.1.1.2, h'.1.2, h'.2⟩

private lemma TM3_5.range3_6_unpack {t : TM3_5} (h : t.allInRange3 = true) :
    inRange t.c3_244 = true ∧ inRange t.c3_333 = true ∧ inRange t.c3_334 = true ∧
    inRange t.c3_344 = true ∧ inRange t.c3_444 = true := by
  unfold TM3_5.allInRange3 TM3_5.allInRange3_6 at h; simp only [Bool.and_eq_true] at h
  have h' := h.2
  exact ⟨h'.1.1.1.1, h'.1.1.1.2, h'.1.1.2, h'.1.2, h'.2⟩

private lemma TM3_5.eval0_abs_le (t : TM3_5) : |t.eval0| ≤ radReal t.mag0 := by
  unfold TM3_5.eval0 TM3_5.mag0; rw [nabs_toReal]

private lemma TM3_5.eval1_abs_le (t : TM3_5) {z : Fin 5 → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    |t.eval1 z| ≤ radReal t.mag1 := by
  unfold TM3_5.eval1 TM3_5.mag1; simp only [radReal_add, nabs_toReal]
  have hs := abs_sum5_le (toReal t.c1_0 * z 0) (toReal t.c1_1 * z 1) (toReal t.c1_2 * z 2)
    (toReal t.c1_3 * z 3) (toReal t.c1_4 * z 4)
  have h0 := abs_mul_le_of_le_one (c := toReal t.c1_0) (hz 0)
  have h1 := abs_mul_le_of_le_one (c := toReal t.c1_1) (hz 1)
  have h2 := abs_mul_le_of_le_one (c := toReal t.c1_2) (hz 2)
  have h3 := abs_mul_le_of_le_one (c := toReal t.c1_3) (hz 3)
  have h4 := abs_mul_le_of_le_one (c := toReal t.c1_4) (hz 4)
  linarith only [hs, h0, h1, h2, h3, h4]

private lemma TM3_5.eval2_0_abs_le (t : TM3_5) {z : Fin 5 → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    |t.eval2_0 z| ≤ radReal t.mag2_0 := by
  unfold TM3_5.eval2_0 TM3_5.mag2_0; simp only [radReal_add, nabs_toReal]
  have hs := abs_sum5_le
    (toReal t.c2_00 * (z 0 * z 0))
    (toReal t.c2_01 * (z 0 * z 1))
    (toReal t.c2_02 * (z 0 * z 2))
    (toReal t.c2_03 * (z 0 * z 3))
    (toReal t.c2_04 * (z 0 * z 4))
  have h0 := abs_mul2_le_of_le_one (c := toReal t.c2_00) (hz 0) (hz 0)
  have h1 := abs_mul2_le_of_le_one (c := toReal t.c2_01) (hz 0) (hz 1)
  have h2 := abs_mul2_le_of_le_one (c := toReal t.c2_02) (hz 0) (hz 2)
  have h3 := abs_mul2_le_of_le_one (c := toReal t.c2_03) (hz 0) (hz 3)
  have h4 := abs_mul2_le_of_le_one (c := toReal t.c2_04) (hz 0) (hz 4)
  linarith only [hs, h0, h1, h2, h3, h4]

private lemma TM3_5.eval2_1_abs_le (t : TM3_5) {z : Fin 5 → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    |t.eval2_1 z| ≤ radReal t.mag2_1 := by
  unfold TM3_5.eval2_1 TM3_5.mag2_1; simp only [radReal_add, nabs_toReal]
  have hs := abs_sum5_le
    (toReal t.c2_11 * (z 1 * z 1))
    (toReal t.c2_12 * (z 1 * z 2))
    (toReal t.c2_13 * (z 1 * z 3))
    (toReal t.c2_14 * (z 1 * z 4))
    (toReal t.c2_22 * (z 2 * z 2))
  have h0 := abs_mul2_le_of_le_one (c := toReal t.c2_11) (hz 1) (hz 1)
  have h1 := abs_mul2_le_of_le_one (c := toReal t.c2_12) (hz 1) (hz 2)
  have h2 := abs_mul2_le_of_le_one (c := toReal t.c2_13) (hz 1) (hz 3)
  have h3 := abs_mul2_le_of_le_one (c := toReal t.c2_14) (hz 1) (hz 4)
  have h4 := abs_mul2_le_of_le_one (c := toReal t.c2_22) (hz 2) (hz 2)
  linarith only [hs, h0, h1, h2, h3, h4]

private lemma TM3_5.eval2_2_abs_le (t : TM3_5) {z : Fin 5 → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    |t.eval2_2 z| ≤ radReal t.mag2_2 := by
  unfold TM3_5.eval2_2 TM3_5.mag2_2; simp only [radReal_add, nabs_toReal]
  have hs := abs_sum5_le
    (toReal t.c2_23 * (z 2 * z 3))
    (toReal t.c2_24 * (z 2 * z 4))
    (toReal t.c2_33 * (z 3 * z 3))
    (toReal t.c2_34 * (z 3 * z 4))
    (toReal t.c2_44 * (z 4 * z 4))
  have h0 := abs_mul2_le_of_le_one (c := toReal t.c2_23) (hz 2) (hz 3)
  have h1 := abs_mul2_le_of_le_one (c := toReal t.c2_24) (hz 2) (hz 4)
  have h2 := abs_mul2_le_of_le_one (c := toReal t.c2_33) (hz 3) (hz 3)
  have h3 := abs_mul2_le_of_le_one (c := toReal t.c2_34) (hz 3) (hz 4)
  have h4 := abs_mul2_le_of_le_one (c := toReal t.c2_44) (hz 4) (hz 4)
  linarith only [hs, h0, h1, h2, h3, h4]

private lemma TM3_5.eval2_abs_le (t : TM3_5) {z : Fin 5 → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    |t.eval2 z| ≤ radReal t.mag2 := by
  unfold TM3_5.eval2 TM3_5.mag2; simp only [radReal_add]
  have h0 := t.eval2_0_abs_le hz
  have h1 := t.eval2_1_abs_le hz
  have h2 := t.eval2_2_abs_le hz
  have s1 := abs_add_le (t.eval2_0 z + t.eval2_1 z) (t.eval2_2 z)
  have s2 := abs_add_le (t.eval2_0 z) (t.eval2_1 z)
  linarith only [s1, s2, h0, h1, h2]

private lemma TM3_5.eval3_0_abs_le (t : TM3_5) {z : Fin 5 → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    |t.eval3_0 z| ≤ radReal t.mag3_0 := by
  unfold TM3_5.eval3_0 TM3_5.mag3_0; simp only [radReal_add, nabs_toReal]
  have hs := abs_sum5_le
    (toReal t.c3_000 * (z 0 * z 0 * z 0))
    (toReal t.c3_001 * (z 0 * z 0 * z 1))
    (toReal t.c3_002 * (z 0 * z 0 * z 2))
    (toReal t.c3_003 * (z 0 * z 0 * z 3))
    (toReal t.c3_004 * (z 0 * z 0 * z 4))
  have h0 := abs_mul3_le_of_le_one (c := toReal t.c3_000)
    (hz 0) (hz 0) (hz 0)
  have h1 := abs_mul3_le_of_le_one (c := toReal t.c3_001)
    (hz 0) (hz 0) (hz 1)
  have h2 := abs_mul3_le_of_le_one (c := toReal t.c3_002)
    (hz 0) (hz 0) (hz 2)
  have h3 := abs_mul3_le_of_le_one (c := toReal t.c3_003)
    (hz 0) (hz 0) (hz 3)
  have h4 := abs_mul3_le_of_le_one (c := toReal t.c3_004)
    (hz 0) (hz 0) (hz 4)
  linarith only [hs, h0, h1, h2, h3, h4]

private lemma TM3_5.eval3_1_abs_le (t : TM3_5) {z : Fin 5 → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    |t.eval3_1 z| ≤ radReal t.mag3_1 := by
  unfold TM3_5.eval3_1 TM3_5.mag3_1; simp only [radReal_add, nabs_toReal]
  have hs := abs_sum5_le
    (toReal t.c3_011 * (z 0 * z 1 * z 1))
    (toReal t.c3_012 * (z 0 * z 1 * z 2))
    (toReal t.c3_013 * (z 0 * z 1 * z 3))
    (toReal t.c3_014 * (z 0 * z 1 * z 4))
    (toReal t.c3_022 * (z 0 * z 2 * z 2))
  have h0 := abs_mul3_le_of_le_one (c := toReal t.c3_011)
    (hz 0) (hz 1) (hz 1)
  have h1 := abs_mul3_le_of_le_one (c := toReal t.c3_012)
    (hz 0) (hz 1) (hz 2)
  have h2 := abs_mul3_le_of_le_one (c := toReal t.c3_013)
    (hz 0) (hz 1) (hz 3)
  have h3 := abs_mul3_le_of_le_one (c := toReal t.c3_014)
    (hz 0) (hz 1) (hz 4)
  have h4 := abs_mul3_le_of_le_one (c := toReal t.c3_022)
    (hz 0) (hz 2) (hz 2)
  linarith only [hs, h0, h1, h2, h3, h4]

private lemma TM3_5.eval3_2_abs_le (t : TM3_5) {z : Fin 5 → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    |t.eval3_2 z| ≤ radReal t.mag3_2 := by
  unfold TM3_5.eval3_2 TM3_5.mag3_2; simp only [radReal_add, nabs_toReal]
  have hs := abs_sum5_le
    (toReal t.c3_023 * (z 0 * z 2 * z 3))
    (toReal t.c3_024 * (z 0 * z 2 * z 4))
    (toReal t.c3_033 * (z 0 * z 3 * z 3))
    (toReal t.c3_034 * (z 0 * z 3 * z 4))
    (toReal t.c3_044 * (z 0 * z 4 * z 4))
  have h0 := abs_mul3_le_of_le_one (c := toReal t.c3_023)
    (hz 0) (hz 2) (hz 3)
  have h1 := abs_mul3_le_of_le_one (c := toReal t.c3_024)
    (hz 0) (hz 2) (hz 4)
  have h2 := abs_mul3_le_of_le_one (c := toReal t.c3_033)
    (hz 0) (hz 3) (hz 3)
  have h3 := abs_mul3_le_of_le_one (c := toReal t.c3_034)
    (hz 0) (hz 3) (hz 4)
  have h4 := abs_mul3_le_of_le_one (c := toReal t.c3_044)
    (hz 0) (hz 4) (hz 4)
  linarith only [hs, h0, h1, h2, h3, h4]

private lemma TM3_5.eval3_3_abs_le (t : TM3_5) {z : Fin 5 → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    |t.eval3_3 z| ≤ radReal t.mag3_3 := by
  unfold TM3_5.eval3_3 TM3_5.mag3_3; simp only [radReal_add, nabs_toReal]
  have hs := abs_sum5_le
    (toReal t.c3_111 * (z 1 * z 1 * z 1))
    (toReal t.c3_112 * (z 1 * z 1 * z 2))
    (toReal t.c3_113 * (z 1 * z 1 * z 3))
    (toReal t.c3_114 * (z 1 * z 1 * z 4))
    (toReal t.c3_122 * (z 1 * z 2 * z 2))
  have h0 := abs_mul3_le_of_le_one (c := toReal t.c3_111)
    (hz 1) (hz 1) (hz 1)
  have h1 := abs_mul3_le_of_le_one (c := toReal t.c3_112)
    (hz 1) (hz 1) (hz 2)
  have h2 := abs_mul3_le_of_le_one (c := toReal t.c3_113)
    (hz 1) (hz 1) (hz 3)
  have h3 := abs_mul3_le_of_le_one (c := toReal t.c3_114)
    (hz 1) (hz 1) (hz 4)
  have h4 := abs_mul3_le_of_le_one (c := toReal t.c3_122)
    (hz 1) (hz 2) (hz 2)
  linarith only [hs, h0, h1, h2, h3, h4]

private lemma TM3_5.eval3_4_abs_le (t : TM3_5) {z : Fin 5 → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    |t.eval3_4 z| ≤ radReal t.mag3_4 := by
  unfold TM3_5.eval3_4 TM3_5.mag3_4; simp only [radReal_add, nabs_toReal]
  have hs := abs_sum5_le
    (toReal t.c3_123 * (z 1 * z 2 * z 3))
    (toReal t.c3_124 * (z 1 * z 2 * z 4))
    (toReal t.c3_133 * (z 1 * z 3 * z 3))
    (toReal t.c3_134 * (z 1 * z 3 * z 4))
    (toReal t.c3_144 * (z 1 * z 4 * z 4))
  have h0 := abs_mul3_le_of_le_one (c := toReal t.c3_123)
    (hz 1) (hz 2) (hz 3)
  have h1 := abs_mul3_le_of_le_one (c := toReal t.c3_124)
    (hz 1) (hz 2) (hz 4)
  have h2 := abs_mul3_le_of_le_one (c := toReal t.c3_133)
    (hz 1) (hz 3) (hz 3)
  have h3 := abs_mul3_le_of_le_one (c := toReal t.c3_134)
    (hz 1) (hz 3) (hz 4)
  have h4 := abs_mul3_le_of_le_one (c := toReal t.c3_144)
    (hz 1) (hz 4) (hz 4)
  linarith only [hs, h0, h1, h2, h3, h4]

private lemma TM3_5.eval3_5_abs_le (t : TM3_5) {z : Fin 5 → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    |t.eval3_5 z| ≤ radReal t.mag3_5 := by
  unfold TM3_5.eval3_5 TM3_5.mag3_5; simp only [radReal_add, nabs_toReal]
  have hs := abs_sum5_le
    (toReal t.c3_222 * (z 2 * z 2 * z 2))
    (toReal t.c3_223 * (z 2 * z 2 * z 3))
    (toReal t.c3_224 * (z 2 * z 2 * z 4))
    (toReal t.c3_233 * (z 2 * z 3 * z 3))
    (toReal t.c3_234 * (z 2 * z 3 * z 4))
  have h0 := abs_mul3_le_of_le_one (c := toReal t.c3_222)
    (hz 2) (hz 2) (hz 2)
  have h1 := abs_mul3_le_of_le_one (c := toReal t.c3_223)
    (hz 2) (hz 2) (hz 3)
  have h2 := abs_mul3_le_of_le_one (c := toReal t.c3_224)
    (hz 2) (hz 2) (hz 4)
  have h3 := abs_mul3_le_of_le_one (c := toReal t.c3_233)
    (hz 2) (hz 3) (hz 3)
  have h4 := abs_mul3_le_of_le_one (c := toReal t.c3_234)
    (hz 2) (hz 3) (hz 4)
  linarith only [hs, h0, h1, h2, h3, h4]

private lemma TM3_5.eval3_6_abs_le (t : TM3_5) {z : Fin 5 → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    |t.eval3_6 z| ≤ radReal t.mag3_6 := by
  unfold TM3_5.eval3_6 TM3_5.mag3_6; simp only [radReal_add, nabs_toReal]
  have hs := abs_sum5_le
    (toReal t.c3_244 * (z 2 * z 4 * z 4))
    (toReal t.c3_333 * (z 3 * z 3 * z 3))
    (toReal t.c3_334 * (z 3 * z 3 * z 4))
    (toReal t.c3_344 * (z 3 * z 4 * z 4))
    (toReal t.c3_444 * (z 4 * z 4 * z 4))
  have h0 := abs_mul3_le_of_le_one (c := toReal t.c3_244)
    (hz 2) (hz 4) (hz 4)
  have h1 := abs_mul3_le_of_le_one (c := toReal t.c3_333)
    (hz 3) (hz 3) (hz 3)
  have h2 := abs_mul3_le_of_le_one (c := toReal t.c3_334)
    (hz 3) (hz 3) (hz 4)
  have h3 := abs_mul3_le_of_le_one (c := toReal t.c3_344)
    (hz 3) (hz 4) (hz 4)
  have h4 := abs_mul3_le_of_le_one (c := toReal t.c3_444)
    (hz 4) (hz 4) (hz 4)
  linarith only [hs, h0, h1, h2, h3, h4]

private lemma TM3_5.eval3_abs_le (t : TM3_5) {z : Fin 5 → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    |t.eval3 z| ≤ radReal t.mag3 := by
  unfold TM3_5.eval3 TM3_5.mag3; simp only [radReal_add]
  have hs := abs_sum7_le (t.eval3_0 z) (t.eval3_1 z) (t.eval3_2 z) (t.eval3_3 z)
    (t.eval3_4 z) (t.eval3_5 z) (t.eval3_6 z)
  have h0 := t.eval3_0_abs_le hz; have h1 := t.eval3_1_abs_le hz
  have h2 := t.eval3_2_abs_le hz; have h3 := t.eval3_3_abs_le hz
  have h4 := t.eval3_4_abs_le hz; have h5 := t.eval3_5_abs_le hz
  have h6 := t.eval3_6_abs_le hz
  linarith only [hs, h0, h1, h2, h3, h4, h5, h6]

private lemma TM3_5.evalPoly_abs_le (t : TM3_5) {z : Fin 5 → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    |t.evalPoly z| ≤ radReal (t.mag0 + t.mag1 + t.mag2 + t.mag3) := by
  unfold TM3_5.evalPoly; simp only [radReal_add]
  have h0 := t.eval0_abs_le; have h1 := t.eval1_abs_le hz
  have h2 := t.eval2_abs_le hz; have h3 := t.eval3_abs_le hz
  have s1 := abs_add_le (t.eval0 + t.eval1 z + t.eval2 z) (t.eval3 z)
  have s2 := abs_add_le (t.eval0 + t.eval1 z) (t.eval2 z)
  have s3 := abs_add_le t.eval0 (t.eval1 z)
  linarith only [s1, s2, s3, h0, h1, h2, h3]

lemma TM3_5.top_sound (f : (Fin 5 → ℝ) → ℝ) : TM3_5.top.Mem f := by
  intro h; simp [TM3_5.top] at h

private lemma TM3_5.withCheck_mem {p : TM3_5} {ok : Bool} {f : (Fin 5 → ℝ) → ℝ}
    (h : ok = true → p.allInRange = true →
      ∀ z : Fin 5 → ℝ, (∀ i, |z i| ≤ 1) → |f z - p.evalPoly z| ≤ radReal p.rad) :
    (TM3_5.withCheck p ok).Mem f := by
  intro hok
  unfold TM3_5.withCheck at hok ⊢
  simp only [Bool.and_eq_true] at hok
  have hr : ({ p with ok := ok && p.allInRange } : TM3_5).allInRange = p.allInRange := by
    cases p; rfl
  have hev : ∀ z, ({ p with ok := ok && p.allInRange } : TM3_5).evalPoly z = p.evalPoly z := by
    intro z; cases p; rfl
  have hrad : ({ p with ok := ok && p.allInRange } : TM3_5).rad = p.rad := by cases p; rfl
  rw [hr]
  refine ⟨hok.2, fun z hz => ?_⟩
  rw [hev, hrad]
  exact h hok.1 hok.2 z hz

lemma TM3_5.const_sound (a : Nat) : (TM3_5.const a).Mem (fun _ => toReal a) := by
  unfold TM3_5.const
  apply TM3_5.withCheck_mem
  intro _ _ z _
  simp [TM3_5.evalPoly, TM3_5.eval0, TM3_5.eval1, TM3_5.eval2, TM3_5.eval2_0, TM3_5.eval2_1,
    TM3_5.eval2_2, TM3_5.eval3, TM3_5.eval3_0, TM3_5.eval3_1, TM3_5.eval3_2, TM3_5.eval3_3,
    TM3_5.eval3_4, TM3_5.eval3_5, TM3_5.eval3_6, toReal_zero, radReal_zero]

lemma TM3_5.fromIv_sound {I : MIv} {f : (Fin 5 → ℝ) → ℝ}
    (hI : ∀ z : Fin 5 → ℝ, (∀ i, |z i| ≤ 1) → I.Mem (f z)) :
    (TM3_5.fromIv I).Mem f := by
  unfold TM3_5.fromIv
  by_cases h1 : I.ok = true
  · simp only [h1, ↓reduceIte]
    apply TM3_5.withCheck_mem
    intro _ _ z hz
    have hm := (MIv.midRad_sound (hI z hz) h1).2
    simpa [TM3_5.evalPoly, TM3_5.eval0, TM3_5.eval1, TM3_5.eval2, TM3_5.eval2_0, TM3_5.eval2_1,
      TM3_5.eval2_2, TM3_5.eval3, TM3_5.eval3_0, TM3_5.eval3_1, TM3_5.eval3_2, TM3_5.eval3_3,
      TM3_5.eval3_4, TM3_5.eval3_5, TM3_5.eval3_6, toReal_zero] using hm
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    exact TM3_5.top_sound f

lemma TM3_5.var_sound (ax : Fin 5) (mid halfW : Nat) :
    (TM3_5.var ax mid halfW).Mem (fun z => toReal mid + toReal halfW * z ax) := by
  unfold TM3_5.var
  apply TM3_5.withCheck_mem
  intro _ _ z _
  fin_cases ax <;>
    simp [TM3_5.evalPoly, TM3_5.eval0, TM3_5.eval1, TM3_5.eval2, TM3_5.eval2_0, TM3_5.eval2_1,
      TM3_5.eval2_2, TM3_5.eval3, TM3_5.eval3_0, TM3_5.eval3_1, TM3_5.eval3_2, TM3_5.eval3_3,
      TM3_5.eval3_4, TM3_5.eval3_5, TM3_5.eval3_6, toReal_zero, radReal_zero]

lemma TM3_5.bound_sound {t : TM3_5} {f : (Fin 5 → ℝ) → ℝ} (ht : t.Mem f)
    {z : Fin 5 → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    t.bound.Mem (f z) := by
  intro hok
  unfold TM3_5.bound at hok ⊢
  by_cases h1 : t.ok = true
  · simp only [h1, ↓reduceIte] at hok ⊢
    rcases ht h1 with ⟨_, hrad⟩
    have hfz := abs_le.mp (hrad z hz)
    set off2 := nabs t.c2_01 +
      nabs t.c2_02 +
      nabs t.c2_03 +
      nabs t.c2_04 +
      nabs t.c2_12 +
      nabs t.c2_13 +
      nabs t.c2_14 +
      nabs t.c2_23 +
      nabs t.c2_24 +
      nabs t.c2_34
    set linOff := t.mag1 + off2 + t.mag3
    set dPos := nposPart t.c2_00 + nposPart t.c2_11 + nposPart t.c2_22 +
      nposPart t.c2_33 + nposPart t.c2_44
    set dNeg := nnegPart t.c2_00 + nnegPart t.c2_11 + nnegPart t.c2_22 +
      nnegPart t.c2_33 + nnegPart t.c2_44
    by_cases h2 : (linOff + dNeg + t.rad).ble t.c0 = true
    · simp only [h2, ↓reduceIte, MIv.mkChecked, Bool.true_and, Bool.and_eq_true] at hok ⊢
      have hle : linOff + dNeg + t.rad ≤ t.c0 := Nat.ble_eq.mp h2
      have h1_abs := abs_le.mp (t.eval1_abs_le hz)
      have h3_abs := abs_le.mp (t.eval3_abs_le hz)
      have h01 := abs_le.mp (abs_mul2_le_of_le_one (c := toReal t.c2_01) (hz 0) (hz 1))
      have h02 := abs_le.mp (abs_mul2_le_of_le_one (c := toReal t.c2_02) (hz 0) (hz 2))
      have h03 := abs_le.mp (abs_mul2_le_of_le_one (c := toReal t.c2_03) (hz 0) (hz 3))
      have h04 := abs_le.mp (abs_mul2_le_of_le_one (c := toReal t.c2_04) (hz 0) (hz 4))
      have h12 := abs_le.mp (abs_mul2_le_of_le_one (c := toReal t.c2_12) (hz 1) (hz 2))
      have h13 := abs_le.mp (abs_mul2_le_of_le_one (c := toReal t.c2_13) (hz 1) (hz 3))
      have h14 := abs_le.mp (abs_mul2_le_of_le_one (c := toReal t.c2_14) (hz 1) (hz 4))
      have h23 := abs_le.mp (abs_mul2_le_of_le_one (c := toReal t.c2_23) (hz 2) (hz 3))
      have h24 := abs_le.mp (abs_mul2_le_of_le_one (c := toReal t.c2_24) (hz 2) (hz 4))
      have h34 := abs_le.mp (abs_mul2_le_of_le_one (c := toReal t.c2_34) (hz 3) (hz 4))
      have d00 := diag_sq_bounds t.c2_00 (hz 0)
      have d11 := diag_sq_bounds t.c2_11 (hz 1)
      have d22 := diag_sq_bounds t.c2_22 (hz 2)
      have d33 := diag_sq_bounds t.c2_33 (hz 3)
      have d44 := diag_sq_bounds t.c2_44 (hz 4)
      refine ⟨hok.1.1, hok.1.2, ?_, ?_⟩
      · rw [toReal_sub_rad hle]
        dsimp only [linOff, off2, dNeg, TM3_5.evalPoly, TM3_5.eval0, TM3_5.eval2,
          TM3_5.eval2_0, TM3_5.eval2_1, TM3_5.eval2_2] at hfz ⊢
        simp only [radReal_add, nabs_toReal]
        linarith only [hfz.1, h1_abs.1, h3_abs.1, h01.1, h02.1, h03.1, h04.1, h12.1, h13.1, h14.1,
          h23.1, h24.1, h34.1, d00.1, d11.1, d22.1, d33.1, d44.1]
      · rw [toReal_add_rad]
        dsimp only [linOff, off2, dPos, TM3_5.evalPoly, TM3_5.eval0, TM3_5.eval2,
          TM3_5.eval2_0, TM3_5.eval2_1, TM3_5.eval2_2] at hfz ⊢
        simp only [radReal_add, nabs_toReal]
        linarith only [hfz.2, h1_abs.2, h3_abs.2, h01.2, h02.2, h03.2, h04.2, h12.2, h13.2, h14.2,
          h23.2, h24.2, h34.2, d00.2, d11.2, d22.2, d33.2, d44.2]
    · simp [h2, MIv.top] at hok
  · simp [h1, MIv.top] at hok

lemma TM3_5.isPos_sound {t : TM3_5} {f : (Fin 5 → ℝ) → ℝ} (ht : t.Mem f)
    (hp : t.isPos = true) {z : Fin 5 → ℝ} (hz : ∀ i, |z i| ≤ 1) : 0 < f z :=
  MIv.isPos_sound (t.bound_sound ht hz) hp

private lemma chunk5_neg {a0 a1 a2 a3 a4 : Nat} (m0 m1 m2 m3 m4 : ℝ)
    (r0 : inRange a0 = true) (r1 : inRange a1 = true) (r2 : inRange a2 = true)
    (r3 : inRange a3 = true) (r4 : inRange a4 = true) :
    toReal (nneg a0) * m0 + toReal (nneg a1) * m1 + toReal (nneg a2) * m2 +
    toReal (nneg a3) * m3 + toReal (nneg a4) * m4 =
    -(toReal a0 * m0 + toReal a1 * m1 + toReal a2 * m2 + toReal a3 * m3 + toReal a4 * m4) := by
  rw [nneg_toReal (nneg_inRange r0).1, nneg_toReal (nneg_inRange r1).1,
      nneg_toReal (nneg_inRange r2).1, nneg_toReal (nneg_inRange r3).1,
      nneg_toReal (nneg_inRange r4).1]; ring

private lemma chunk5_add {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Nat} (m0 m1 m2 m3 m4 : ℝ)
    (ra0 : inRange a0 = true) (ra1 : inRange a1 = true) (ra2 : inRange a2 = true)
    (ra3 : inRange a3 = true) (ra4 : inRange a4 = true)
    (rb0 : inRange b0 = true) (rb1 : inRange b1 = true) (rb2 : inRange b2 = true)
    (rb3 : inRange b3 = true) (rb4 : inRange b4 = true) :
    toReal (nadd a0 b0) * m0 + toReal (nadd a1 b1) * m1 + toReal (nadd a2 b2) * m2 +
    toReal (nadd a3 b3) * m3 + toReal (nadd a4 b4) * m4 =
    (toReal a0 * m0 + toReal a1 * m1 + toReal a2 * m2 + toReal a3 * m3 + toReal a4 * m4) +
    (toReal b0 * m0 + toReal b1 * m1 + toReal b2 * m2 + toReal b3 * m3 + toReal b4 * m4) := by
  rw [nadd_toReal (nadd_valid_of_inRange ra0 rb0), nadd_toReal (nadd_valid_of_inRange ra1 rb1),
      nadd_toReal (nadd_valid_of_inRange ra2 rb2), nadd_toReal (nadd_valid_of_inRange ra3 rb3),
      nadd_toReal (nadd_valid_of_inRange ra4 rb4)]; ring

private lemma chunk5_sub {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Nat} (m0 m1 m2 m3 m4 : ℝ)
    (ra0 : inRange a0 = true) (ra1 : inRange a1 = true) (ra2 : inRange a2 = true)
    (ra3 : inRange a3 = true) (ra4 : inRange a4 = true)
    (rb0 : inRange b0 = true) (rb1 : inRange b1 = true) (rb2 : inRange b2 = true)
    (rb3 : inRange b3 = true) (rb4 : inRange b4 = true) :
    toReal (nsub a0 b0) * m0 + toReal (nsub a1 b1) * m1 + toReal (nsub a2 b2) * m2 +
    toReal (nsub a3 b3) * m3 + toReal (nsub a4 b4) * m4 =
    (toReal a0 * m0 + toReal a1 * m1 + toReal a2 * m2 + toReal a3 * m3 + toReal a4 * m4) -
    (toReal b0 * m0 + toReal b1 * m1 + toReal b2 * m2 + toReal b3 * m3 + toReal b4 * m4) := by
  rw [nsub_toReal (nsub_valid_of_inRange ra0 rb0), nsub_toReal (nsub_valid_of_inRange ra1 rb1),
      nsub_toReal (nsub_valid_of_inRange ra2 rb2), nsub_toReal (nsub_valid_of_inRange ra3 rb3),
      nsub_toReal (nsub_valid_of_inRange ra4 rb4)]; ring

private lemma chunk5_scale_err {s a0 a1 a2 a3 a4 : Nat} {m0 m1 m2 m3 m4 : ℝ}
    (hs : inRange s = true)
    (r0 : inRange a0 = true) (r1 : inRange a1 = true) (r2 : inRange a2 = true)
    (r3 : inRange a3 = true) (r4 : inRange a4 = true)
    (hm0 : |m0| ≤ 1) (hm1 : |m1| ≤ 1) (hm2 : |m2| ≤ 1) (hm3 : |m3| ≤ 1) (hm4 : |m4| ≤ 1) :
    |(toReal (nmul s a0) * m0 + toReal (nmul s a1) * m1 + toReal (nmul s a2) * m2 +
      toReal (nmul s a3) * m3 + toReal (nmul s a4) * m4) -
     toReal s * (toReal a0 * m0 + toReal a1 * m1 + toReal a2 * m2 +
       toReal a3 * m3 + toReal a4 * m4)| ≤ radReal 5 := by
  have hid : (toReal (nmul s a0) * m0 + toReal (nmul s a1) * m1 + toReal (nmul s a2) * m2 +
      toReal (nmul s a3) * m3 + toReal (nmul s a4) * m4) -
     toReal s * (toReal a0 * m0 + toReal a1 * m1 + toReal a2 * m2 +
       toReal a3 * m3 + toReal a4 * m4) =
      (toReal (nmul s a0) - toReal s * toReal a0) * m0 +
      (toReal (nmul s a1) - toReal s * toReal a1) * m1 +
      (toReal (nmul s a2) - toReal s * toReal a2) * m2 +
      (toReal (nmul s a3) - toReal s * toReal a3) * m3 +
      (toReal (nmul s a4) - toReal s * toReal a4) * m4 := by ring
  rw [hid]
  have hs5 := abs_sum5_le
    ((toReal (nmul s a0) - toReal s * toReal a0) * m0)
    ((toReal (nmul s a1) - toReal s * toReal a1) * m1)
    ((toReal (nmul s a2) - toReal s * toReal a2) * m2)
    ((toReal (nmul s a3) - toReal s * toReal a3) * m3)
    ((toReal (nmul s a4) - toReal s * toReal a4) * m4)
  have e0 := (abs_mul_le_of_le_one hm0).trans (nmul_props hs r0).2
  have e1 := (abs_mul_le_of_le_one hm1).trans (nmul_props hs r1).2
  have e2 := (abs_mul_le_of_le_one hm2).trans (nmul_props hs r2).2
  have e3 := (abs_mul_le_of_le_one hm3).trans (nmul_props hs r3).2
  have e4 := (abs_mul_le_of_le_one hm4).trans (nmul_props hs r4).2
  have hr5 : radReal 1 + radReal 1 + radReal 1 + radReal 1 + radReal 1 = radReal 5 := by
    simp only [← radReal_add]
  linarith only [hs5, e0, e1, e2, e3, e4, hr5]

private lemma chunk5_err_sum {u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 m0 m1 m2 m3 m4 : ℝ}
    {k0 k1 k2 k3 k4 K : Nat} (hK : k0 + k1 + k2 + k3 + k4 = K)
    (e0 : |u0 - v0| ≤ radReal k0) (e1 : |u1 - v1| ≤ radReal k1) (e2 : |u2 - v2| ≤ radReal k2)
    (e3 : |u3 - v3| ≤ radReal k3) (e4 : |u4 - v4| ≤ radReal k4)
    (hm0 : |m0| ≤ 1) (hm1 : |m1| ≤ 1) (hm2 : |m2| ≤ 1) (hm3 : |m3| ≤ 1) (hm4 : |m4| ≤ 1) :
    |(u0 * m0 + u1 * m1 + u2 * m2 + u3 * m3 + u4 * m4) -
     (v0 * m0 + v1 * m1 + v2 * m2 + v3 * m3 + v4 * m4)| ≤
      radReal K := by
  subst hK
  have hid : (u0 * m0 + u1 * m1 + u2 * m2 + u3 * m3 + u4 * m4) -
      (v0 * m0 + v1 * m1 + v2 * m2 + v3 * m3 + v4 * m4) =
      (u0 - v0) * m0 + (u1 - v1) * m1 + (u2 - v2) * m2 + (u3 - v3) * m3 + (u4 - v4) * m4 := by
    ring
  rw [hid]; simp only [radReal_add]
  have hs := abs_sum5_le ((u0 - v0) * m0) ((u1 - v1) * m1) ((u2 - v2) * m2)
    ((u3 - v3) * m3) ((u4 - v4) * m4)
  have h0 := (abs_mul_le_of_le_one hm0).trans e0
  have h1 := (abs_mul_le_of_le_one hm1).trans e1
  have h2 := (abs_mul_le_of_le_one hm2).trans e2
  have h3 := (abs_mul_le_of_le_one hm3).trans e3
  have h4 := (abs_mul_le_of_le_one hm4).trans e4
  linarith only [hs, h0, h1, h2, h3, h4]

private lemma abs_mul2_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]; calc |x| * |y| ≤ 1 * 1 := mul_le_mul hx hy (abs_nonneg y) zero_le_one
  _ = 1 := one_mul 1

private lemma abs_mul3_one {x y w : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hw : |w| ≤ 1) :
    |x * y * w| ≤ 1 := by
  exact abs_mul2_one (abs_mul2_one hx hy) hw

lemma TM3_5.neg_sound {t : TM3_5} {f : (Fin 5 → ℝ) → ℝ} (ht : t.Mem f) :
    t.neg.Mem (fun z => -f z) := by
  unfold TM3_5.neg
  by_cases h1 : t.ok = true
  · simp only [h1, ↓reduceIte]
    apply TM3_5.withCheck_mem
    intro _ _ z hz
    rcases ht h1 with ⟨hr, hrad⟩
    rcases TM3_5.allInRange_split hr with ⟨r0, r1, r2, r3⟩
    rcases TM3_5.range1_unpack r1 with ⟨a1_0, a1_1, a1_2, a1_3, a1_4⟩
    rcases TM3_5.range2_0_unpack r2 with ⟨a2_0_0, a2_0_1, a2_0_2, a2_0_3, a2_0_4⟩
    rcases TM3_5.range2_1_unpack r2 with ⟨a2_1_0, a2_1_1, a2_1_2, a2_1_3, a2_1_4⟩
    rcases TM3_5.range2_2_unpack r2 with ⟨a2_2_0, a2_2_1, a2_2_2, a2_2_3, a2_2_4⟩
    rcases TM3_5.range3_0_unpack r3 with ⟨a3_0_0, a3_0_1, a3_0_2, a3_0_3, a3_0_4⟩
    rcases TM3_5.range3_1_unpack r3 with ⟨a3_1_0, a3_1_1, a3_1_2, a3_1_3, a3_1_4⟩
    rcases TM3_5.range3_2_unpack r3 with ⟨a3_2_0, a3_2_1, a3_2_2, a3_2_3, a3_2_4⟩
    rcases TM3_5.range3_3_unpack r3 with ⟨a3_3_0, a3_3_1, a3_3_2, a3_3_3, a3_3_4⟩
    rcases TM3_5.range3_4_unpack r3 with ⟨a3_4_0, a3_4_1, a3_4_2, a3_4_3, a3_4_4⟩
    rcases TM3_5.range3_5_unpack r3 with ⟨a3_5_0, a3_5_1, a3_5_2, a3_5_3, a3_5_4⟩
    rcases TM3_5.range3_6_unpack r3 with ⟨a3_6_0, a3_6_1, a3_6_2, a3_6_3, a3_6_4⟩
    have h0 : toReal (nneg t.c0) = -t.eval0 := nneg_toReal (nneg_inRange r0).1
    have h1e := chunk5_neg (z 0) (z 1) (z 2) (z 3) (z 4) a1_0 a1_1 a1_2 a1_3 a1_4
    have h2_0 := chunk5_neg (z 0 * z 0) (z 0 * z 1) (z 0 * z 2) (z 0 * z 3) (z 0 * z 4)
      a2_0_0 a2_0_1 a2_0_2 a2_0_3 a2_0_4
    have h2_1 := chunk5_neg (z 1 * z 1) (z 1 * z 2) (z 1 * z 3) (z 1 * z 4) (z 2 * z 2)
      a2_1_0 a2_1_1 a2_1_2 a2_1_3 a2_1_4
    have h2_2 := chunk5_neg (z 2 * z 3) (z 2 * z 4) (z 3 * z 3) (z 3 * z 4) (z 4 * z 4)
      a2_2_0 a2_2_1 a2_2_2 a2_2_3 a2_2_4
    have h3_0 := chunk5_neg
      (z 0 * z 0 * z 0) (z 0 * z 0 * z 1) (z 0 * z 0 * z 2) (z 0 * z 0 * z 3) (z 0 * z 0 * z 4)
      a3_0_0 a3_0_1 a3_0_2 a3_0_3 a3_0_4
    have h3_1 := chunk5_neg
      (z 0 * z 1 * z 1) (z 0 * z 1 * z 2) (z 0 * z 1 * z 3) (z 0 * z 1 * z 4) (z 0 * z 2 * z 2)
      a3_1_0 a3_1_1 a3_1_2 a3_1_3 a3_1_4
    have h3_2 := chunk5_neg
      (z 0 * z 2 * z 3) (z 0 * z 2 * z 4) (z 0 * z 3 * z 3) (z 0 * z 3 * z 4) (z 0 * z 4 * z 4)
      a3_2_0 a3_2_1 a3_2_2 a3_2_3 a3_2_4
    have h3_3 := chunk5_neg
      (z 1 * z 1 * z 1) (z 1 * z 1 * z 2) (z 1 * z 1 * z 3) (z 1 * z 1 * z 4) (z 1 * z 2 * z 2)
      a3_3_0 a3_3_1 a3_3_2 a3_3_3 a3_3_4
    have h3_4 := chunk5_neg
      (z 1 * z 2 * z 3) (z 1 * z 2 * z 4) (z 1 * z 3 * z 3) (z 1 * z 3 * z 4) (z 1 * z 4 * z 4)
      a3_4_0 a3_4_1 a3_4_2 a3_4_3 a3_4_4
    have h3_5 := chunk5_neg
      (z 2 * z 2 * z 2) (z 2 * z 2 * z 3) (z 2 * z 2 * z 4) (z 2 * z 3 * z 3) (z 2 * z 3 * z 4)
      a3_5_0 a3_5_1 a3_5_2 a3_5_3 a3_5_4
    have h3_6 := chunk5_neg
      (z 2 * z 4 * z 4) (z 3 * z 3 * z 3) (z 3 * z 3 * z 4) (z 3 * z 4 * z 4) (z 4 * z 4 * z 4)
      a3_6_0 a3_6_1 a3_6_2 a3_6_3 a3_6_4
    set p : TM3_5 := ⟨
      nneg t.c0, nneg t.c1_0, nneg t.c1_1, nneg t.c1_2,
      nneg t.c1_3, nneg t.c1_4, nneg t.c2_00, nneg t.c2_01,
      nneg t.c2_02, nneg t.c2_03, nneg t.c2_04, nneg t.c2_11,
      nneg t.c2_12, nneg t.c2_13, nneg t.c2_14, nneg t.c2_22,
      nneg t.c2_23, nneg t.c2_24, nneg t.c2_33, nneg t.c2_34,
      nneg t.c2_44, nneg t.c3_000, nneg t.c3_001, nneg t.c3_002,
      nneg t.c3_003, nneg t.c3_004, nneg t.c3_011, nneg t.c3_012,
      nneg t.c3_013, nneg t.c3_014, nneg t.c3_022, nneg t.c3_023,
      nneg t.c3_024, nneg t.c3_033, nneg t.c3_034, nneg t.c3_044,
      nneg t.c3_111, nneg t.c3_112, nneg t.c3_113, nneg t.c3_114,
      nneg t.c3_122, nneg t.c3_123, nneg t.c3_124, nneg t.c3_133,
      nneg t.c3_134, nneg t.c3_144, nneg t.c3_222, nneg t.c3_223,
      nneg t.c3_224, nneg t.c3_233, nneg t.c3_234, nneg t.c3_244,
      nneg t.c3_333, nneg t.c3_334, nneg t.c3_344, nneg t.c3_444,
      t.rad, true⟩
    have heq : p.evalPoly z = -t.evalPoly z := by
      dsimp only [p, TM3_5.evalPoly, TM3_5.eval0, TM3_5.eval1, TM3_5.eval2, TM3_5.eval2_0,
        TM3_5.eval2_1, TM3_5.eval2_2, TM3_5.eval3, TM3_5.eval3_0, TM3_5.eval3_1, TM3_5.eval3_2,
        TM3_5.eval3_3, TM3_5.eval3_4, TM3_5.eval3_5, TM3_5.eval3_6] at h0 ⊢
      linarith only [h0, h1e, h2_0, h2_1, h2_2, h3_0, h3_1, h3_2, h3_3, h3_4, h3_5, h3_6]
    change |-f z - p.evalPoly z| ≤ radReal t.rad
    have hdiff : -f z - p.evalPoly z = -(f z - t.evalPoly z) := by rw [heq]; ring
    rw [hdiff, abs_neg]
    exact hrad z hz
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    exact TM3_5.top_sound _

lemma TM3_5.add_sound {a b : TM3_5} {f g : (Fin 5 → ℝ) → ℝ}
    (ha : a.Mem f) (hb : b.Mem g) : (a.add b).Mem (fun z => f z + g z) := by
  unfold TM3_5.add
  by_cases h1 : (a.ok && b.ok) = true
  · simp only [h1, ↓reduceIte]
    apply TM3_5.withCheck_mem
    intro _ _ z hz
    simp only [Bool.and_eq_true] at h1
    rcases ha h1.1 with ⟨ra, hra⟩
    rcases hb h1.2 with ⟨rb, hrb⟩
    rcases TM3_5.allInRange_split ra with ⟨ra0, ra1, ra2, ra3⟩
    rcases TM3_5.allInRange_split rb with ⟨rb0, rb1, rb2, rb3⟩
    rcases TM3_5.range1_unpack ra1 with ⟨a1_0, a1_1, a1_2, a1_3, a1_4⟩
    rcases TM3_5.range1_unpack rb1 with ⟨b1_0, b1_1, b1_2, b1_3, b1_4⟩
    rcases TM3_5.range2_0_unpack ra2 with ⟨a2_0_0, a2_0_1, a2_0_2, a2_0_3, a2_0_4⟩
    rcases TM3_5.range2_0_unpack rb2 with ⟨b2_0_0, b2_0_1, b2_0_2, b2_0_3, b2_0_4⟩
    rcases TM3_5.range2_1_unpack ra2 with ⟨a2_1_0, a2_1_1, a2_1_2, a2_1_3, a2_1_4⟩
    rcases TM3_5.range2_1_unpack rb2 with ⟨b2_1_0, b2_1_1, b2_1_2, b2_1_3, b2_1_4⟩
    rcases TM3_5.range2_2_unpack ra2 with ⟨a2_2_0, a2_2_1, a2_2_2, a2_2_3, a2_2_4⟩
    rcases TM3_5.range2_2_unpack rb2 with ⟨b2_2_0, b2_2_1, b2_2_2, b2_2_3, b2_2_4⟩
    rcases TM3_5.range3_0_unpack ra3 with ⟨a3_0_0, a3_0_1, a3_0_2, a3_0_3, a3_0_4⟩
    rcases TM3_5.range3_0_unpack rb3 with ⟨b3_0_0, b3_0_1, b3_0_2, b3_0_3, b3_0_4⟩
    rcases TM3_5.range3_1_unpack ra3 with ⟨a3_1_0, a3_1_1, a3_1_2, a3_1_3, a3_1_4⟩
    rcases TM3_5.range3_1_unpack rb3 with ⟨b3_1_0, b3_1_1, b3_1_2, b3_1_3, b3_1_4⟩
    rcases TM3_5.range3_2_unpack ra3 with ⟨a3_2_0, a3_2_1, a3_2_2, a3_2_3, a3_2_4⟩
    rcases TM3_5.range3_2_unpack rb3 with ⟨b3_2_0, b3_2_1, b3_2_2, b3_2_3, b3_2_4⟩
    rcases TM3_5.range3_3_unpack ra3 with ⟨a3_3_0, a3_3_1, a3_3_2, a3_3_3, a3_3_4⟩
    rcases TM3_5.range3_3_unpack rb3 with ⟨b3_3_0, b3_3_1, b3_3_2, b3_3_3, b3_3_4⟩
    rcases TM3_5.range3_4_unpack ra3 with ⟨a3_4_0, a3_4_1, a3_4_2, a3_4_3, a3_4_4⟩
    rcases TM3_5.range3_4_unpack rb3 with ⟨b3_4_0, b3_4_1, b3_4_2, b3_4_3, b3_4_4⟩
    rcases TM3_5.range3_5_unpack ra3 with ⟨a3_5_0, a3_5_1, a3_5_2, a3_5_3, a3_5_4⟩
    rcases TM3_5.range3_5_unpack rb3 with ⟨b3_5_0, b3_5_1, b3_5_2, b3_5_3, b3_5_4⟩
    rcases TM3_5.range3_6_unpack ra3 with ⟨a3_6_0, a3_6_1, a3_6_2, a3_6_3, a3_6_4⟩
    rcases TM3_5.range3_6_unpack rb3 with ⟨b3_6_0, b3_6_1, b3_6_2, b3_6_3, b3_6_4⟩
    set p : TM3_5 := ⟨
      nadd a.c0 b.c0, nadd a.c1_0 b.c1_0, nadd a.c1_1 b.c1_1,
      nadd a.c1_2 b.c1_2, nadd a.c1_3 b.c1_3, nadd a.c1_4 b.c1_4,
      nadd a.c2_00 b.c2_00, nadd a.c2_01 b.c2_01, nadd a.c2_02 b.c2_02,
      nadd a.c2_03 b.c2_03, nadd a.c2_04 b.c2_04, nadd a.c2_11 b.c2_11,
      nadd a.c2_12 b.c2_12, nadd a.c2_13 b.c2_13, nadd a.c2_14 b.c2_14,
      nadd a.c2_22 b.c2_22, nadd a.c2_23 b.c2_23, nadd a.c2_24 b.c2_24,
      nadd a.c2_33 b.c2_33, nadd a.c2_34 b.c2_34, nadd a.c2_44 b.c2_44,
      nadd a.c3_000 b.c3_000, nadd a.c3_001 b.c3_001, nadd a.c3_002 b.c3_002,
      nadd a.c3_003 b.c3_003, nadd a.c3_004 b.c3_004, nadd a.c3_011 b.c3_011,
      nadd a.c3_012 b.c3_012, nadd a.c3_013 b.c3_013, nadd a.c3_014 b.c3_014,
      nadd a.c3_022 b.c3_022, nadd a.c3_023 b.c3_023, nadd a.c3_024 b.c3_024,
      nadd a.c3_033 b.c3_033, nadd a.c3_034 b.c3_034, nadd a.c3_044 b.c3_044,
      nadd a.c3_111 b.c3_111, nadd a.c3_112 b.c3_112, nadd a.c3_113 b.c3_113,
      nadd a.c3_114 b.c3_114, nadd a.c3_122 b.c3_122, nadd a.c3_123 b.c3_123,
      nadd a.c3_124 b.c3_124, nadd a.c3_133 b.c3_133, nadd a.c3_134 b.c3_134,
      nadd a.c3_144 b.c3_144, nadd a.c3_222 b.c3_222, nadd a.c3_223 b.c3_223,
      nadd a.c3_224 b.c3_224, nadd a.c3_233 b.c3_233, nadd a.c3_234 b.c3_234,
      nadd a.c3_244 b.c3_244, nadd a.c3_333 b.c3_333, nadd a.c3_334 b.c3_334,
      nadd a.c3_344 b.c3_344, nadd a.c3_444 b.c3_444,
      a.rad + b.rad, true⟩
    have h0 : toReal (nadd a.c0 b.c0) = a.eval0 + b.eval0 :=
      nadd_toReal (nadd_valid_of_inRange ra0 rb0)
    have h1e := chunk5_add (z 0) (z 1) (z 2) (z 3) (z 4)
      a1_0 a1_1 a1_2 a1_3 a1_4 b1_0 b1_1 b1_2 b1_3 b1_4
    have h2_0 := chunk5_add (z 0 * z 0) (z 0 * z 1) (z 0 * z 2) (z 0 * z 3) (z 0 * z 4)
      a2_0_0 a2_0_1 a2_0_2 a2_0_3 a2_0_4
      b2_0_0 b2_0_1 b2_0_2 b2_0_3 b2_0_4
    have h2_1 := chunk5_add (z 1 * z 1) (z 1 * z 2) (z 1 * z 3) (z 1 * z 4) (z 2 * z 2)
      a2_1_0 a2_1_1 a2_1_2 a2_1_3 a2_1_4
      b2_1_0 b2_1_1 b2_1_2 b2_1_3 b2_1_4
    have h2_2 := chunk5_add (z 2 * z 3) (z 2 * z 4) (z 3 * z 3) (z 3 * z 4) (z 4 * z 4)
      a2_2_0 a2_2_1 a2_2_2 a2_2_3 a2_2_4
      b2_2_0 b2_2_1 b2_2_2 b2_2_3 b2_2_4
    have h3_0 := chunk5_add
      (z 0 * z 0 * z 0) (z 0 * z 0 * z 1) (z 0 * z 0 * z 2) (z 0 * z 0 * z 3) (z 0 * z 0 * z 4)
      a3_0_0 a3_0_1 a3_0_2 a3_0_3 a3_0_4
      b3_0_0 b3_0_1 b3_0_2 b3_0_3 b3_0_4
    have h3_1 := chunk5_add
      (z 0 * z 1 * z 1) (z 0 * z 1 * z 2) (z 0 * z 1 * z 3) (z 0 * z 1 * z 4) (z 0 * z 2 * z 2)
      a3_1_0 a3_1_1 a3_1_2 a3_1_3 a3_1_4
      b3_1_0 b3_1_1 b3_1_2 b3_1_3 b3_1_4
    have h3_2 := chunk5_add
      (z 0 * z 2 * z 3) (z 0 * z 2 * z 4) (z 0 * z 3 * z 3) (z 0 * z 3 * z 4) (z 0 * z 4 * z 4)
      a3_2_0 a3_2_1 a3_2_2 a3_2_3 a3_2_4
      b3_2_0 b3_2_1 b3_2_2 b3_2_3 b3_2_4
    have h3_3 := chunk5_add
      (z 1 * z 1 * z 1) (z 1 * z 1 * z 2) (z 1 * z 1 * z 3) (z 1 * z 1 * z 4) (z 1 * z 2 * z 2)
      a3_3_0 a3_3_1 a3_3_2 a3_3_3 a3_3_4
      b3_3_0 b3_3_1 b3_3_2 b3_3_3 b3_3_4
    have h3_4 := chunk5_add
      (z 1 * z 2 * z 3) (z 1 * z 2 * z 4) (z 1 * z 3 * z 3) (z 1 * z 3 * z 4) (z 1 * z 4 * z 4)
      a3_4_0 a3_4_1 a3_4_2 a3_4_3 a3_4_4
      b3_4_0 b3_4_1 b3_4_2 b3_4_3 b3_4_4
    have h3_5 := chunk5_add
      (z 2 * z 2 * z 2) (z 2 * z 2 * z 3) (z 2 * z 2 * z 4) (z 2 * z 3 * z 3) (z 2 * z 3 * z 4)
      a3_5_0 a3_5_1 a3_5_2 a3_5_3 a3_5_4
      b3_5_0 b3_5_1 b3_5_2 b3_5_3 b3_5_4
    have h3_6 := chunk5_add
      (z 2 * z 4 * z 4) (z 3 * z 3 * z 3) (z 3 * z 3 * z 4) (z 3 * z 4 * z 4) (z 4 * z 4 * z 4)
      a3_6_0 a3_6_1 a3_6_2 a3_6_3 a3_6_4
      b3_6_0 b3_6_1 b3_6_2 b3_6_3 b3_6_4
    have heq : p.evalPoly z = a.evalPoly z + b.evalPoly z := by
      dsimp only [p, TM3_5.evalPoly, TM3_5.eval0, TM3_5.eval1, TM3_5.eval2, TM3_5.eval2_0,
        TM3_5.eval2_1, TM3_5.eval2_2, TM3_5.eval3, TM3_5.eval3_0, TM3_5.eval3_1, TM3_5.eval3_2,
        TM3_5.eval3_3, TM3_5.eval3_4, TM3_5.eval3_5, TM3_5.eval3_6] at h0 ⊢
      linarith only [h0, h1e, h2_0, h2_1, h2_2, h3_0, h3_1, h3_2, h3_3, h3_4, h3_5, h3_6]
    change |f z + g z - p.evalPoly z| ≤ radReal (a.rad + b.rad)
    have hdiff : f z + g z - p.evalPoly z =
        (f z - a.evalPoly z) + (g z - b.evalPoly z) := by rw [heq]; ring
    rw [hdiff, radReal_add]
    exact (abs_add_le _ _).trans (add_le_add (hra z hz) (hrb z hz))
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    exact TM3_5.top_sound _

lemma TM3_5.sub_sound {a b : TM3_5} {f g : (Fin 5 → ℝ) → ℝ}
    (ha : a.Mem f) (hb : b.Mem g) : (a.sub b).Mem (fun z => f z - g z) := by
  unfold TM3_5.sub
  by_cases h1 : (a.ok && b.ok) = true
  · simp only [h1, ↓reduceIte]
    apply TM3_5.withCheck_mem
    intro _ _ z hz
    simp only [Bool.and_eq_true] at h1
    rcases ha h1.1 with ⟨ra, hra⟩
    rcases hb h1.2 with ⟨rb, hrb⟩
    rcases TM3_5.allInRange_split ra with ⟨ra0, ra1, ra2, ra3⟩
    rcases TM3_5.allInRange_split rb with ⟨rb0, rb1, rb2, rb3⟩
    rcases TM3_5.range1_unpack ra1 with ⟨a1_0, a1_1, a1_2, a1_3, a1_4⟩
    rcases TM3_5.range1_unpack rb1 with ⟨b1_0, b1_1, b1_2, b1_3, b1_4⟩
    rcases TM3_5.range2_0_unpack ra2 with ⟨a2_0_0, a2_0_1, a2_0_2, a2_0_3, a2_0_4⟩
    rcases TM3_5.range2_0_unpack rb2 with ⟨b2_0_0, b2_0_1, b2_0_2, b2_0_3, b2_0_4⟩
    rcases TM3_5.range2_1_unpack ra2 with ⟨a2_1_0, a2_1_1, a2_1_2, a2_1_3, a2_1_4⟩
    rcases TM3_5.range2_1_unpack rb2 with ⟨b2_1_0, b2_1_1, b2_1_2, b2_1_3, b2_1_4⟩
    rcases TM3_5.range2_2_unpack ra2 with ⟨a2_2_0, a2_2_1, a2_2_2, a2_2_3, a2_2_4⟩
    rcases TM3_5.range2_2_unpack rb2 with ⟨b2_2_0, b2_2_1, b2_2_2, b2_2_3, b2_2_4⟩
    rcases TM3_5.range3_0_unpack ra3 with ⟨a3_0_0, a3_0_1, a3_0_2, a3_0_3, a3_0_4⟩
    rcases TM3_5.range3_0_unpack rb3 with ⟨b3_0_0, b3_0_1, b3_0_2, b3_0_3, b3_0_4⟩
    rcases TM3_5.range3_1_unpack ra3 with ⟨a3_1_0, a3_1_1, a3_1_2, a3_1_3, a3_1_4⟩
    rcases TM3_5.range3_1_unpack rb3 with ⟨b3_1_0, b3_1_1, b3_1_2, b3_1_3, b3_1_4⟩
    rcases TM3_5.range3_2_unpack ra3 with ⟨a3_2_0, a3_2_1, a3_2_2, a3_2_3, a3_2_4⟩
    rcases TM3_5.range3_2_unpack rb3 with ⟨b3_2_0, b3_2_1, b3_2_2, b3_2_3, b3_2_4⟩
    rcases TM3_5.range3_3_unpack ra3 with ⟨a3_3_0, a3_3_1, a3_3_2, a3_3_3, a3_3_4⟩
    rcases TM3_5.range3_3_unpack rb3 with ⟨b3_3_0, b3_3_1, b3_3_2, b3_3_3, b3_3_4⟩
    rcases TM3_5.range3_4_unpack ra3 with ⟨a3_4_0, a3_4_1, a3_4_2, a3_4_3, a3_4_4⟩
    rcases TM3_5.range3_4_unpack rb3 with ⟨b3_4_0, b3_4_1, b3_4_2, b3_4_3, b3_4_4⟩
    rcases TM3_5.range3_5_unpack ra3 with ⟨a3_5_0, a3_5_1, a3_5_2, a3_5_3, a3_5_4⟩
    rcases TM3_5.range3_5_unpack rb3 with ⟨b3_5_0, b3_5_1, b3_5_2, b3_5_3, b3_5_4⟩
    rcases TM3_5.range3_6_unpack ra3 with ⟨a3_6_0, a3_6_1, a3_6_2, a3_6_3, a3_6_4⟩
    rcases TM3_5.range3_6_unpack rb3 with ⟨b3_6_0, b3_6_1, b3_6_2, b3_6_3, b3_6_4⟩
    set p : TM3_5 := ⟨
      nsub a.c0 b.c0, nsub a.c1_0 b.c1_0, nsub a.c1_1 b.c1_1,
      nsub a.c1_2 b.c1_2, nsub a.c1_3 b.c1_3, nsub a.c1_4 b.c1_4,
      nsub a.c2_00 b.c2_00, nsub a.c2_01 b.c2_01, nsub a.c2_02 b.c2_02,
      nsub a.c2_03 b.c2_03, nsub a.c2_04 b.c2_04, nsub a.c2_11 b.c2_11,
      nsub a.c2_12 b.c2_12, nsub a.c2_13 b.c2_13, nsub a.c2_14 b.c2_14,
      nsub a.c2_22 b.c2_22, nsub a.c2_23 b.c2_23, nsub a.c2_24 b.c2_24,
      nsub a.c2_33 b.c2_33, nsub a.c2_34 b.c2_34, nsub a.c2_44 b.c2_44,
      nsub a.c3_000 b.c3_000, nsub a.c3_001 b.c3_001, nsub a.c3_002 b.c3_002,
      nsub a.c3_003 b.c3_003, nsub a.c3_004 b.c3_004, nsub a.c3_011 b.c3_011,
      nsub a.c3_012 b.c3_012, nsub a.c3_013 b.c3_013, nsub a.c3_014 b.c3_014,
      nsub a.c3_022 b.c3_022, nsub a.c3_023 b.c3_023, nsub a.c3_024 b.c3_024,
      nsub a.c3_033 b.c3_033, nsub a.c3_034 b.c3_034, nsub a.c3_044 b.c3_044,
      nsub a.c3_111 b.c3_111, nsub a.c3_112 b.c3_112, nsub a.c3_113 b.c3_113,
      nsub a.c3_114 b.c3_114, nsub a.c3_122 b.c3_122, nsub a.c3_123 b.c3_123,
      nsub a.c3_124 b.c3_124, nsub a.c3_133 b.c3_133, nsub a.c3_134 b.c3_134,
      nsub a.c3_144 b.c3_144, nsub a.c3_222 b.c3_222, nsub a.c3_223 b.c3_223,
      nsub a.c3_224 b.c3_224, nsub a.c3_233 b.c3_233, nsub a.c3_234 b.c3_234,
      nsub a.c3_244 b.c3_244, nsub a.c3_333 b.c3_333, nsub a.c3_334 b.c3_334,
      nsub a.c3_344 b.c3_344, nsub a.c3_444 b.c3_444,
      a.rad + b.rad, true⟩
    have h0 : toReal (nsub a.c0 b.c0) = a.eval0 - b.eval0 :=
      nsub_toReal (nsub_valid_of_inRange ra0 rb0)
    have h1e := chunk5_sub (z 0) (z 1) (z 2) (z 3) (z 4)
      a1_0 a1_1 a1_2 a1_3 a1_4 b1_0 b1_1 b1_2 b1_3 b1_4
    have h2_0 := chunk5_sub (z 0 * z 0) (z 0 * z 1) (z 0 * z 2) (z 0 * z 3) (z 0 * z 4)
      a2_0_0 a2_0_1 a2_0_2 a2_0_3 a2_0_4
      b2_0_0 b2_0_1 b2_0_2 b2_0_3 b2_0_4
    have h2_1 := chunk5_sub (z 1 * z 1) (z 1 * z 2) (z 1 * z 3) (z 1 * z 4) (z 2 * z 2)
      a2_1_0 a2_1_1 a2_1_2 a2_1_3 a2_1_4
      b2_1_0 b2_1_1 b2_1_2 b2_1_3 b2_1_4
    have h2_2 := chunk5_sub (z 2 * z 3) (z 2 * z 4) (z 3 * z 3) (z 3 * z 4) (z 4 * z 4)
      a2_2_0 a2_2_1 a2_2_2 a2_2_3 a2_2_4
      b2_2_0 b2_2_1 b2_2_2 b2_2_3 b2_2_4
    have h3_0 := chunk5_sub
      (z 0 * z 0 * z 0) (z 0 * z 0 * z 1) (z 0 * z 0 * z 2) (z 0 * z 0 * z 3) (z 0 * z 0 * z 4)
      a3_0_0 a3_0_1 a3_0_2 a3_0_3 a3_0_4
      b3_0_0 b3_0_1 b3_0_2 b3_0_3 b3_0_4
    have h3_1 := chunk5_sub
      (z 0 * z 1 * z 1) (z 0 * z 1 * z 2) (z 0 * z 1 * z 3) (z 0 * z 1 * z 4) (z 0 * z 2 * z 2)
      a3_1_0 a3_1_1 a3_1_2 a3_1_3 a3_1_4
      b3_1_0 b3_1_1 b3_1_2 b3_1_3 b3_1_4
    have h3_2 := chunk5_sub
      (z 0 * z 2 * z 3) (z 0 * z 2 * z 4) (z 0 * z 3 * z 3) (z 0 * z 3 * z 4) (z 0 * z 4 * z 4)
      a3_2_0 a3_2_1 a3_2_2 a3_2_3 a3_2_4
      b3_2_0 b3_2_1 b3_2_2 b3_2_3 b3_2_4
    have h3_3 := chunk5_sub
      (z 1 * z 1 * z 1) (z 1 * z 1 * z 2) (z 1 * z 1 * z 3) (z 1 * z 1 * z 4) (z 1 * z 2 * z 2)
      a3_3_0 a3_3_1 a3_3_2 a3_3_3 a3_3_4
      b3_3_0 b3_3_1 b3_3_2 b3_3_3 b3_3_4
    have h3_4 := chunk5_sub
      (z 1 * z 2 * z 3) (z 1 * z 2 * z 4) (z 1 * z 3 * z 3) (z 1 * z 3 * z 4) (z 1 * z 4 * z 4)
      a3_4_0 a3_4_1 a3_4_2 a3_4_3 a3_4_4
      b3_4_0 b3_4_1 b3_4_2 b3_4_3 b3_4_4
    have h3_5 := chunk5_sub
      (z 2 * z 2 * z 2) (z 2 * z 2 * z 3) (z 2 * z 2 * z 4) (z 2 * z 3 * z 3) (z 2 * z 3 * z 4)
      a3_5_0 a3_5_1 a3_5_2 a3_5_3 a3_5_4
      b3_5_0 b3_5_1 b3_5_2 b3_5_3 b3_5_4
    have h3_6 := chunk5_sub
      (z 2 * z 4 * z 4) (z 3 * z 3 * z 3) (z 3 * z 3 * z 4) (z 3 * z 4 * z 4) (z 4 * z 4 * z 4)
      a3_6_0 a3_6_1 a3_6_2 a3_6_3 a3_6_4
      b3_6_0 b3_6_1 b3_6_2 b3_6_3 b3_6_4
    have heq : p.evalPoly z = a.evalPoly z - b.evalPoly z := by
      dsimp only [p, TM3_5.evalPoly, TM3_5.eval0, TM3_5.eval1, TM3_5.eval2, TM3_5.eval2_0,
        TM3_5.eval2_1, TM3_5.eval2_2, TM3_5.eval3, TM3_5.eval3_0, TM3_5.eval3_1, TM3_5.eval3_2,
        TM3_5.eval3_3, TM3_5.eval3_4, TM3_5.eval3_5, TM3_5.eval3_6] at h0 ⊢
      linarith only [h0, h1e, h2_0, h2_1, h2_2, h3_0, h3_1, h3_2, h3_3, h3_4, h3_5, h3_6]
    change |f z - g z - p.evalPoly z| ≤ radReal (a.rad + b.rad)
    have hdiff : f z - g z - p.evalPoly z =
        (f z - a.evalPoly z) - (g z - b.evalPoly z) := by rw [heq]; ring
    rw [hdiff, radReal_add]
    exact (abs_sub _ _).trans (add_le_add (hra z hz) (hrb z hz))
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    exact TM3_5.top_sound _

lemma TM3_5.scale_sound (s : Nat) {t : TM3_5} {f : (Fin 5 → ℝ) → ℝ} (ht : t.Mem f) :
    (TM3_5.scale s t).Mem (fun z => toReal s * f z) := by
  unfold TM3_5.scale
  by_cases h1 : (t.ok && inRange s) = true
  · simp only [h1, ↓reduceIte]
    apply TM3_5.withCheck_mem
    intro _ _ z hz
    simp only [Bool.and_eq_true] at h1
    rcases ht h1.1 with ⟨rt, hrt⟩
    have hs := h1.2
    rcases TM3_5.allInRange_split rt with ⟨r0, r1, r2, r3⟩
    rcases TM3_5.range1_unpack r1 with ⟨a1_0, a1_1, a1_2, a1_3, a1_4⟩
    rcases TM3_5.range2_0_unpack r2 with ⟨a2_0_0, a2_0_1, a2_0_2, a2_0_3, a2_0_4⟩
    rcases TM3_5.range2_1_unpack r2 with ⟨a2_1_0, a2_1_1, a2_1_2, a2_1_3, a2_1_4⟩
    rcases TM3_5.range2_2_unpack r2 with ⟨a2_2_0, a2_2_1, a2_2_2, a2_2_3, a2_2_4⟩
    rcases TM3_5.range3_0_unpack r3 with ⟨a3_0_0, a3_0_1, a3_0_2, a3_0_3, a3_0_4⟩
    rcases TM3_5.range3_1_unpack r3 with ⟨a3_1_0, a3_1_1, a3_1_2, a3_1_3, a3_1_4⟩
    rcases TM3_5.range3_2_unpack r3 with ⟨a3_2_0, a3_2_1, a3_2_2, a3_2_3, a3_2_4⟩
    rcases TM3_5.range3_3_unpack r3 with ⟨a3_3_0, a3_3_1, a3_3_2, a3_3_3, a3_3_4⟩
    rcases TM3_5.range3_4_unpack r3 with ⟨a3_4_0, a3_4_1, a3_4_2, a3_4_3, a3_4_4⟩
    rcases TM3_5.range3_5_unpack r3 with ⟨a3_5_0, a3_5_1, a3_5_2, a3_5_3, a3_5_4⟩
    rcases TM3_5.range3_6_unpack r3 with ⟨a3_6_0, a3_6_1, a3_6_2, a3_6_3, a3_6_4⟩
    set p : TM3_5 := ⟨
      nmul s t.c0, nmul s t.c1_0, nmul s t.c1_1, nmul s t.c1_2,
      nmul s t.c1_3, nmul s t.c1_4, nmul s t.c2_00, nmul s t.c2_01,
      nmul s t.c2_02, nmul s t.c2_03, nmul s t.c2_04, nmul s t.c2_11,
      nmul s t.c2_12, nmul s t.c2_13, nmul s t.c2_14, nmul s t.c2_22,
      nmul s t.c2_23, nmul s t.c2_24, nmul s t.c2_33, nmul s t.c2_34,
      nmul s t.c2_44, nmul s t.c3_000, nmul s t.c3_001, nmul s t.c3_002,
      nmul s t.c3_003, nmul s t.c3_004, nmul s t.c3_011, nmul s t.c3_012,
      nmul s t.c3_013, nmul s t.c3_014, nmul s t.c3_022, nmul s t.c3_023,
      nmul s t.c3_024, nmul s t.c3_033, nmul s t.c3_034, nmul s t.c3_044,
      nmul s t.c3_111, nmul s t.c3_112, nmul s t.c3_113, nmul s t.c3_114,
      nmul s t.c3_122, nmul s t.c3_123, nmul s t.c3_124, nmul s t.c3_133,
      nmul s t.c3_134, nmul s t.c3_144, nmul s t.c3_222, nmul s t.c3_223,
      nmul s t.c3_224, nmul s t.c3_233, nmul s t.c3_234, nmul s t.c3_244,
      nmul s t.c3_333, nmul s t.c3_334, nmul s t.c3_344, nmul s t.c3_444,
      rmulHi (nabs s) t.rad + 56, true⟩
    have e0 : |p.eval0 - toReal s * t.eval0| ≤ radReal 1 := (nmul_props hs r0).2
    have e1 : |p.eval1 z - toReal s * t.eval1 z| ≤ radReal 5 :=
      chunk5_scale_err hs a1_0 a1_1 a1_2 a1_3 a1_4 (hz 0) (hz 1) (hz 2) (hz 3) (hz 4)
    have e2_0 : |p.eval2_0 z - toReal s * t.eval2_0 z| ≤ radReal 5 :=
      chunk5_scale_err hs a2_0_0 a2_0_1 a2_0_2 a2_0_3 a2_0_4
        (abs_mul2_one (hz 0) (hz 0)) (abs_mul2_one (hz 0) (hz 1))
        (abs_mul2_one (hz 0) (hz 2)) (abs_mul2_one (hz 0) (hz 3)) (abs_mul2_one (hz 0) (hz 4))
    have e2_1 : |p.eval2_1 z - toReal s * t.eval2_1 z| ≤ radReal 5 :=
      chunk5_scale_err hs a2_1_0 a2_1_1 a2_1_2 a2_1_3 a2_1_4
        (abs_mul2_one (hz 1) (hz 1)) (abs_mul2_one (hz 1) (hz 2))
        (abs_mul2_one (hz 1) (hz 3)) (abs_mul2_one (hz 1) (hz 4)) (abs_mul2_one (hz 2) (hz 2))
    have e2_2 : |p.eval2_2 z - toReal s * t.eval2_2 z| ≤ radReal 5 :=
      chunk5_scale_err hs a2_2_0 a2_2_1 a2_2_2 a2_2_3 a2_2_4
        (abs_mul2_one (hz 2) (hz 3)) (abs_mul2_one (hz 2) (hz 4))
        (abs_mul2_one (hz 3) (hz 3)) (abs_mul2_one (hz 3) (hz 4)) (abs_mul2_one (hz 4) (hz 4))
    have e3_0 : |p.eval3_0 z - toReal s * t.eval3_0 z| ≤ radReal 5 :=
      chunk5_scale_err hs a3_0_0 a3_0_1 a3_0_2 a3_0_3 a3_0_4
        (abs_mul3_one (hz 0) (hz 0) (hz 0)) (abs_mul3_one (hz 0) (hz 0) (hz 1))
        (abs_mul3_one (hz 0) (hz 0) (hz 2)) (abs_mul3_one (hz 0) (hz 0) (hz 3))
        (abs_mul3_one (hz 0) (hz 0) (hz 4))
    have e3_1 : |p.eval3_1 z - toReal s * t.eval3_1 z| ≤ radReal 5 :=
      chunk5_scale_err hs a3_1_0 a3_1_1 a3_1_2 a3_1_3 a3_1_4
        (abs_mul3_one (hz 0) (hz 1) (hz 1)) (abs_mul3_one (hz 0) (hz 1) (hz 2))
        (abs_mul3_one (hz 0) (hz 1) (hz 3)) (abs_mul3_one (hz 0) (hz 1) (hz 4))
        (abs_mul3_one (hz 0) (hz 2) (hz 2))
    have e3_2 : |p.eval3_2 z - toReal s * t.eval3_2 z| ≤ radReal 5 :=
      chunk5_scale_err hs a3_2_0 a3_2_1 a3_2_2 a3_2_3 a3_2_4
        (abs_mul3_one (hz 0) (hz 2) (hz 3)) (abs_mul3_one (hz 0) (hz 2) (hz 4))
        (abs_mul3_one (hz 0) (hz 3) (hz 3)) (abs_mul3_one (hz 0) (hz 3) (hz 4))
        (abs_mul3_one (hz 0) (hz 4) (hz 4))
    have e3_3 : |p.eval3_3 z - toReal s * t.eval3_3 z| ≤ radReal 5 :=
      chunk5_scale_err hs a3_3_0 a3_3_1 a3_3_2 a3_3_3 a3_3_4
        (abs_mul3_one (hz 1) (hz 1) (hz 1)) (abs_mul3_one (hz 1) (hz 1) (hz 2))
        (abs_mul3_one (hz 1) (hz 1) (hz 3)) (abs_mul3_one (hz 1) (hz 1) (hz 4))
        (abs_mul3_one (hz 1) (hz 2) (hz 2))
    have e3_4 : |p.eval3_4 z - toReal s * t.eval3_4 z| ≤ radReal 5 :=
      chunk5_scale_err hs a3_4_0 a3_4_1 a3_4_2 a3_4_3 a3_4_4
        (abs_mul3_one (hz 1) (hz 2) (hz 3)) (abs_mul3_one (hz 1) (hz 2) (hz 4))
        (abs_mul3_one (hz 1) (hz 3) (hz 3)) (abs_mul3_one (hz 1) (hz 3) (hz 4))
        (abs_mul3_one (hz 1) (hz 4) (hz 4))
    have e3_5 : |p.eval3_5 z - toReal s * t.eval3_5 z| ≤ radReal 5 :=
      chunk5_scale_err hs a3_5_0 a3_5_1 a3_5_2 a3_5_3 a3_5_4
        (abs_mul3_one (hz 2) (hz 2) (hz 2)) (abs_mul3_one (hz 2) (hz 2) (hz 3))
        (abs_mul3_one (hz 2) (hz 2) (hz 4)) (abs_mul3_one (hz 2) (hz 3) (hz 3))
        (abs_mul3_one (hz 2) (hz 3) (hz 4))
    have e3_6 : |p.eval3_6 z - toReal s * t.eval3_6 z| ≤ radReal 5 :=
      chunk5_scale_err hs a3_6_0 a3_6_1 a3_6_2 a3_6_3 a3_6_4
        (abs_mul3_one (hz 2) (hz 4) (hz 4)) (abs_mul3_one (hz 3) (hz 3) (hz 3))
        (abs_mul3_one (hz 3) (hz 3) (hz 4)) (abs_mul3_one (hz 3) (hz 4) (hz 4))
        (abs_mul3_one (hz 4) (hz 4) (hz 4))
    have hrem : |toReal s * (f z - t.evalPoly z)| ≤ radReal (rmulHi (nabs s) t.rad) := by
      rw [abs_mul, ← nabs_toReal]
      exact (mul_le_mul_of_nonneg_left (hrt z hz) (radReal_nonneg _)).trans
        (le_rmulHi (nabs s) t.rad)
    have hdiff : toReal s * f z - p.evalPoly z =
        toReal s * (f z - t.evalPoly z) -
        ((p.eval0 - toReal s * t.eval0) + (p.eval1 z - toReal s * t.eval1 z) +
         (p.eval2_0 z - toReal s * t.eval2_0 z) + (p.eval2_1 z - toReal s * t.eval2_1 z) +
         (p.eval2_2 z - toReal s * t.eval2_2 z) +
         ((p.eval3_0 z - toReal s * t.eval3_0 z) + (p.eval3_1 z - toReal s * t.eval3_1 z) +
          (p.eval3_2 z - toReal s * t.eval3_2 z) + (p.eval3_3 z - toReal s * t.eval3_3 z) +
          (p.eval3_4 z - toReal s * t.eval3_4 z) + (p.eval3_5 z - toReal s * t.eval3_5 z) +
          (p.eval3_6 z - toReal s * t.eval3_6 z))) := by
      dsimp only [TM3_5.evalPoly, TM3_5.eval2, TM3_5.eval3]; ring
    change |toReal s * f z - p.evalPoly z| ≤ radReal (rmulHi (nabs s) t.rad + 56)
    rw [hdiff, radReal_add]
    have s0 := abs_sub (toReal s * (f z - t.evalPoly z))
      ((p.eval0 - toReal s * t.eval0) + (p.eval1 z - toReal s * t.eval1 z) +
       (p.eval2_0 z - toReal s * t.eval2_0 z) + (p.eval2_1 z - toReal s * t.eval2_1 z) +
       (p.eval2_2 z - toReal s * t.eval2_2 z) +
       ((p.eval3_0 z - toReal s * t.eval3_0 z) + (p.eval3_1 z - toReal s * t.eval3_1 z) +
        (p.eval3_2 z - toReal s * t.eval3_2 z) + (p.eval3_3 z - toReal s * t.eval3_3 z) +
        (p.eval3_4 z - toReal s * t.eval3_4 z) + (p.eval3_5 z - toReal s * t.eval3_5 z) +
        (p.eval3_6 z - toReal s * t.eval3_6 z)))
    have s1 := abs_add_le
      ((p.eval0 - toReal s * t.eval0) + (p.eval1 z - toReal s * t.eval1 z) +
       (p.eval2_0 z - toReal s * t.eval2_0 z) + (p.eval2_1 z - toReal s * t.eval2_1 z) +
       (p.eval2_2 z - toReal s * t.eval2_2 z))
      ((p.eval3_0 z - toReal s * t.eval3_0 z) + (p.eval3_1 z - toReal s * t.eval3_1 z) +
       (p.eval3_2 z - toReal s * t.eval3_2 z) + (p.eval3_3 z - toReal s * t.eval3_3 z) +
       (p.eval3_4 z - toReal s * t.eval3_4 z) + (p.eval3_5 z - toReal s * t.eval3_5 z) +
       (p.eval3_6 z - toReal s * t.eval3_6 z))
    have s2 := abs_sum5_le (p.eval0 - toReal s * t.eval0) (p.eval1 z - toReal s * t.eval1 z)
      (p.eval2_0 z - toReal s * t.eval2_0 z) (p.eval2_1 z - toReal s * t.eval2_1 z)
      (p.eval2_2 z - toReal s * t.eval2_2 z)
    have s3 := abs_sum7_le
      (p.eval3_0 z - toReal s * t.eval3_0 z) (p.eval3_1 z - toReal s * t.eval3_1 z)
      (p.eval3_2 z - toReal s * t.eval3_2 z) (p.eval3_3 z - toReal s * t.eval3_3 z)
      (p.eval3_4 z - toReal s * t.eval3_4 z) (p.eval3_5 z - toReal s * t.eval3_5 z)
      (p.eval3_6 z - toReal s * t.eval3_6 z)
    have h56 : radReal 1 + radReal 5 + radReal 5 + radReal 5 + radReal 5 +
        (radReal 5 + radReal 5 + radReal 5 + radReal 5 + radReal 5 + radReal 5 + radReal 5) =
        radReal 56 := by simp only [← radReal_add]
    linarith only [s0, s1, s2, s3, hrem, e0, e1, e2_0, e2_1, e2_2,
      e3_0, e3_1, e3_2, e3_3, e3_4, e3_5, e3_6, h56]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    exact TM3_5.top_sound _

private lemma TM3_5.poly_mul_d2 (a b : TM3_5) (z : Fin 5 → ℝ) :
    a.eval0 * b.eval2 z + a.eval1 z * b.eval1 z + a.eval2 z * b.eval0 =
    ((toReal a.c0 * toReal b.c2_00 + toReal a.c1_0 * toReal b.c1_0 +
      toReal a.c2_00 * toReal b.c0) * (z 0 * z 0) +
     (toReal a.c0 * toReal b.c2_01 + toReal a.c1_0 * toReal b.c1_1 +
      toReal a.c1_1 * toReal b.c1_0 + toReal a.c2_01 * toReal b.c0) * (z 0 * z 1) +
     (toReal a.c0 * toReal b.c2_02 + toReal a.c1_0 * toReal b.c1_2 +
      toReal a.c1_2 * toReal b.c1_0 + toReal a.c2_02 * toReal b.c0) * (z 0 * z 2) +
     (toReal a.c0 * toReal b.c2_03 + toReal a.c1_0 * toReal b.c1_3 +
      toReal a.c1_3 * toReal b.c1_0 + toReal a.c2_03 * toReal b.c0) * (z 0 * z 3) +
     (toReal a.c0 * toReal b.c2_04 + toReal a.c1_0 * toReal b.c1_4 +
      toReal a.c1_4 * toReal b.c1_0 + toReal a.c2_04 * toReal b.c0) * (z 0 * z 4)) +
    ((toReal a.c0 * toReal b.c2_11 + toReal a.c1_1 * toReal b.c1_1 +
      toReal a.c2_11 * toReal b.c0) * (z 1 * z 1) +
     (toReal a.c0 * toReal b.c2_12 + toReal a.c1_1 * toReal b.c1_2 +
      toReal a.c1_2 * toReal b.c1_1 + toReal a.c2_12 * toReal b.c0) * (z 1 * z 2) +
     (toReal a.c0 * toReal b.c2_13 + toReal a.c1_1 * toReal b.c1_3 +
      toReal a.c1_3 * toReal b.c1_1 + toReal a.c2_13 * toReal b.c0) * (z 1 * z 3) +
     (toReal a.c0 * toReal b.c2_14 + toReal a.c1_1 * toReal b.c1_4 +
      toReal a.c1_4 * toReal b.c1_1 + toReal a.c2_14 * toReal b.c0) * (z 1 * z 4) +
     (toReal a.c0 * toReal b.c2_22 + toReal a.c1_2 * toReal b.c1_2 +
      toReal a.c2_22 * toReal b.c0) * (z 2 * z 2)) +
    ((toReal a.c0 * toReal b.c2_23 + toReal a.c1_2 * toReal b.c1_3 +
      toReal a.c1_3 * toReal b.c1_2 + toReal a.c2_23 * toReal b.c0) * (z 2 * z 3) +
     (toReal a.c0 * toReal b.c2_24 + toReal a.c1_2 * toReal b.c1_4 +
      toReal a.c1_4 * toReal b.c1_2 + toReal a.c2_24 * toReal b.c0) * (z 2 * z 4) +
     (toReal a.c0 * toReal b.c2_33 + toReal a.c1_3 * toReal b.c1_3 +
      toReal a.c2_33 * toReal b.c0) * (z 3 * z 3) +
     (toReal a.c0 * toReal b.c2_34 + toReal a.c1_3 * toReal b.c1_4 +
      toReal a.c1_4 * toReal b.c1_3 + toReal a.c2_34 * toReal b.c0) * (z 3 * z 4) +
     (toReal a.c0 * toReal b.c2_44 + toReal a.c1_4 * toReal b.c1_4 +
      toReal a.c2_44 * toReal b.c0) * (z 4 * z 4)) := by
  dsimp only [TM3_5.eval0, TM3_5.eval1, TM3_5.eval2, TM3_5.eval2_0, TM3_5.eval2_1,
    TM3_5.eval2_2]
  ring

private lemma TM3_5.poly_mul_d3 (a b : TM3_5) (z : Fin 5 → ℝ) :
    a.eval0 * b.eval3 z + a.eval1 z * b.eval2 z +
    a.eval2 z * b.eval1 z + a.eval3 z * b.eval0 =
    ((toReal a.c0 * toReal b.c3_000 +
      toReal a.c1_0 * toReal b.c2_00 +
      toReal a.c2_00 * toReal b.c1_0 +
      toReal a.c3_000 * toReal b.c0) * (z 0 * z 0 * z 0) +
     (toReal a.c0 * toReal b.c3_001 +
      toReal a.c1_0 * toReal b.c2_01 +
      toReal a.c1_1 * toReal b.c2_00 +
      toReal a.c2_00 * toReal b.c1_1 +
      toReal a.c2_01 * toReal b.c1_0 +
      toReal a.c3_001 * toReal b.c0) * (z 0 * z 0 * z 1) +
     (toReal a.c0 * toReal b.c3_002 +
      toReal a.c1_0 * toReal b.c2_02 +
      toReal a.c1_2 * toReal b.c2_00 +
      toReal a.c2_00 * toReal b.c1_2 +
      toReal a.c2_02 * toReal b.c1_0 +
      toReal a.c3_002 * toReal b.c0) * (z 0 * z 0 * z 2) +
     (toReal a.c0 * toReal b.c3_003 +
      toReal a.c1_0 * toReal b.c2_03 +
      toReal a.c1_3 * toReal b.c2_00 +
      toReal a.c2_00 * toReal b.c1_3 +
      toReal a.c2_03 * toReal b.c1_0 +
      toReal a.c3_003 * toReal b.c0) * (z 0 * z 0 * z 3) +
     (toReal a.c0 * toReal b.c3_004 +
      toReal a.c1_0 * toReal b.c2_04 +
      toReal a.c1_4 * toReal b.c2_00 +
      toReal a.c2_00 * toReal b.c1_4 +
      toReal a.c2_04 * toReal b.c1_0 +
      toReal a.c3_004 * toReal b.c0) * (z 0 * z 0 * z 4)) +
    ((toReal a.c0 * toReal b.c3_011 +
      toReal a.c1_0 * toReal b.c2_11 +
      toReal a.c1_1 * toReal b.c2_01 +
      toReal a.c2_01 * toReal b.c1_1 +
      toReal a.c2_11 * toReal b.c1_0 +
      toReal a.c3_011 * toReal b.c0) * (z 0 * z 1 * z 1) +
     (toReal a.c0 * toReal b.c3_012 +
      toReal a.c1_0 * toReal b.c2_12 +
      toReal a.c1_1 * toReal b.c2_02 +
      toReal a.c1_2 * toReal b.c2_01 +
      toReal a.c2_01 * toReal b.c1_2 +
      toReal a.c2_02 * toReal b.c1_1 +
      toReal a.c2_12 * toReal b.c1_0 +
      toReal a.c3_012 * toReal b.c0) * (z 0 * z 1 * z 2) +
     (toReal a.c0 * toReal b.c3_013 +
      toReal a.c1_0 * toReal b.c2_13 +
      toReal a.c1_1 * toReal b.c2_03 +
      toReal a.c1_3 * toReal b.c2_01 +
      toReal a.c2_01 * toReal b.c1_3 +
      toReal a.c2_03 * toReal b.c1_1 +
      toReal a.c2_13 * toReal b.c1_0 +
      toReal a.c3_013 * toReal b.c0) * (z 0 * z 1 * z 3) +
     (toReal a.c0 * toReal b.c3_014 +
      toReal a.c1_0 * toReal b.c2_14 +
      toReal a.c1_1 * toReal b.c2_04 +
      toReal a.c1_4 * toReal b.c2_01 +
      toReal a.c2_01 * toReal b.c1_4 +
      toReal a.c2_04 * toReal b.c1_1 +
      toReal a.c2_14 * toReal b.c1_0 +
      toReal a.c3_014 * toReal b.c0) * (z 0 * z 1 * z 4) +
     (toReal a.c0 * toReal b.c3_022 +
      toReal a.c1_0 * toReal b.c2_22 +
      toReal a.c1_2 * toReal b.c2_02 +
      toReal a.c2_02 * toReal b.c1_2 +
      toReal a.c2_22 * toReal b.c1_0 +
      toReal a.c3_022 * toReal b.c0) * (z 0 * z 2 * z 2)) +
    ((toReal a.c0 * toReal b.c3_023 +
      toReal a.c1_0 * toReal b.c2_23 +
      toReal a.c1_2 * toReal b.c2_03 +
      toReal a.c1_3 * toReal b.c2_02 +
      toReal a.c2_02 * toReal b.c1_3 +
      toReal a.c2_03 * toReal b.c1_2 +
      toReal a.c2_23 * toReal b.c1_0 +
      toReal a.c3_023 * toReal b.c0) * (z 0 * z 2 * z 3) +
     (toReal a.c0 * toReal b.c3_024 +
      toReal a.c1_0 * toReal b.c2_24 +
      toReal a.c1_2 * toReal b.c2_04 +
      toReal a.c1_4 * toReal b.c2_02 +
      toReal a.c2_02 * toReal b.c1_4 +
      toReal a.c2_04 * toReal b.c1_2 +
      toReal a.c2_24 * toReal b.c1_0 +
      toReal a.c3_024 * toReal b.c0) * (z 0 * z 2 * z 4) +
     (toReal a.c0 * toReal b.c3_033 +
      toReal a.c1_0 * toReal b.c2_33 +
      toReal a.c1_3 * toReal b.c2_03 +
      toReal a.c2_03 * toReal b.c1_3 +
      toReal a.c2_33 * toReal b.c1_0 +
      toReal a.c3_033 * toReal b.c0) * (z 0 * z 3 * z 3) +
     (toReal a.c0 * toReal b.c3_034 +
      toReal a.c1_0 * toReal b.c2_34 +
      toReal a.c1_3 * toReal b.c2_04 +
      toReal a.c1_4 * toReal b.c2_03 +
      toReal a.c2_03 * toReal b.c1_4 +
      toReal a.c2_04 * toReal b.c1_3 +
      toReal a.c2_34 * toReal b.c1_0 +
      toReal a.c3_034 * toReal b.c0) * (z 0 * z 3 * z 4) +
     (toReal a.c0 * toReal b.c3_044 +
      toReal a.c1_0 * toReal b.c2_44 +
      toReal a.c1_4 * toReal b.c2_04 +
      toReal a.c2_04 * toReal b.c1_4 +
      toReal a.c2_44 * toReal b.c1_0 +
      toReal a.c3_044 * toReal b.c0) * (z 0 * z 4 * z 4)) +
    ((toReal a.c0 * toReal b.c3_111 +
      toReal a.c1_1 * toReal b.c2_11 +
      toReal a.c2_11 * toReal b.c1_1 +
      toReal a.c3_111 * toReal b.c0) * (z 1 * z 1 * z 1) +
     (toReal a.c0 * toReal b.c3_112 +
      toReal a.c1_1 * toReal b.c2_12 +
      toReal a.c1_2 * toReal b.c2_11 +
      toReal a.c2_11 * toReal b.c1_2 +
      toReal a.c2_12 * toReal b.c1_1 +
      toReal a.c3_112 * toReal b.c0) * (z 1 * z 1 * z 2) +
     (toReal a.c0 * toReal b.c3_113 +
      toReal a.c1_1 * toReal b.c2_13 +
      toReal a.c1_3 * toReal b.c2_11 +
      toReal a.c2_11 * toReal b.c1_3 +
      toReal a.c2_13 * toReal b.c1_1 +
      toReal a.c3_113 * toReal b.c0) * (z 1 * z 1 * z 3) +
     (toReal a.c0 * toReal b.c3_114 +
      toReal a.c1_1 * toReal b.c2_14 +
      toReal a.c1_4 * toReal b.c2_11 +
      toReal a.c2_11 * toReal b.c1_4 +
      toReal a.c2_14 * toReal b.c1_1 +
      toReal a.c3_114 * toReal b.c0) * (z 1 * z 1 * z 4) +
     (toReal a.c0 * toReal b.c3_122 +
      toReal a.c1_1 * toReal b.c2_22 +
      toReal a.c1_2 * toReal b.c2_12 +
      toReal a.c2_12 * toReal b.c1_2 +
      toReal a.c2_22 * toReal b.c1_1 +
      toReal a.c3_122 * toReal b.c0) * (z 1 * z 2 * z 2)) +
    ((toReal a.c0 * toReal b.c3_123 +
      toReal a.c1_1 * toReal b.c2_23 +
      toReal a.c1_2 * toReal b.c2_13 +
      toReal a.c1_3 * toReal b.c2_12 +
      toReal a.c2_12 * toReal b.c1_3 +
      toReal a.c2_13 * toReal b.c1_2 +
      toReal a.c2_23 * toReal b.c1_1 +
      toReal a.c3_123 * toReal b.c0) * (z 1 * z 2 * z 3) +
     (toReal a.c0 * toReal b.c3_124 +
      toReal a.c1_1 * toReal b.c2_24 +
      toReal a.c1_2 * toReal b.c2_14 +
      toReal a.c1_4 * toReal b.c2_12 +
      toReal a.c2_12 * toReal b.c1_4 +
      toReal a.c2_14 * toReal b.c1_2 +
      toReal a.c2_24 * toReal b.c1_1 +
      toReal a.c3_124 * toReal b.c0) * (z 1 * z 2 * z 4) +
     (toReal a.c0 * toReal b.c3_133 +
      toReal a.c1_1 * toReal b.c2_33 +
      toReal a.c1_3 * toReal b.c2_13 +
      toReal a.c2_13 * toReal b.c1_3 +
      toReal a.c2_33 * toReal b.c1_1 +
      toReal a.c3_133 * toReal b.c0) * (z 1 * z 3 * z 3) +
     (toReal a.c0 * toReal b.c3_134 +
      toReal a.c1_1 * toReal b.c2_34 +
      toReal a.c1_3 * toReal b.c2_14 +
      toReal a.c1_4 * toReal b.c2_13 +
      toReal a.c2_13 * toReal b.c1_4 +
      toReal a.c2_14 * toReal b.c1_3 +
      toReal a.c2_34 * toReal b.c1_1 +
      toReal a.c3_134 * toReal b.c0) * (z 1 * z 3 * z 4) +
     (toReal a.c0 * toReal b.c3_144 +
      toReal a.c1_1 * toReal b.c2_44 +
      toReal a.c1_4 * toReal b.c2_14 +
      toReal a.c2_14 * toReal b.c1_4 +
      toReal a.c2_44 * toReal b.c1_1 +
      toReal a.c3_144 * toReal b.c0) * (z 1 * z 4 * z 4)) +
    ((toReal a.c0 * toReal b.c3_222 +
      toReal a.c1_2 * toReal b.c2_22 +
      toReal a.c2_22 * toReal b.c1_2 +
      toReal a.c3_222 * toReal b.c0) * (z 2 * z 2 * z 2) +
     (toReal a.c0 * toReal b.c3_223 +
      toReal a.c1_2 * toReal b.c2_23 +
      toReal a.c1_3 * toReal b.c2_22 +
      toReal a.c2_22 * toReal b.c1_3 +
      toReal a.c2_23 * toReal b.c1_2 +
      toReal a.c3_223 * toReal b.c0) * (z 2 * z 2 * z 3) +
     (toReal a.c0 * toReal b.c3_224 +
      toReal a.c1_2 * toReal b.c2_24 +
      toReal a.c1_4 * toReal b.c2_22 +
      toReal a.c2_22 * toReal b.c1_4 +
      toReal a.c2_24 * toReal b.c1_2 +
      toReal a.c3_224 * toReal b.c0) * (z 2 * z 2 * z 4) +
     (toReal a.c0 * toReal b.c3_233 +
      toReal a.c1_2 * toReal b.c2_33 +
      toReal a.c1_3 * toReal b.c2_23 +
      toReal a.c2_23 * toReal b.c1_3 +
      toReal a.c2_33 * toReal b.c1_2 +
      toReal a.c3_233 * toReal b.c0) * (z 2 * z 3 * z 3) +
     (toReal a.c0 * toReal b.c3_234 +
      toReal a.c1_2 * toReal b.c2_34 +
      toReal a.c1_3 * toReal b.c2_24 +
      toReal a.c1_4 * toReal b.c2_23 +
      toReal a.c2_23 * toReal b.c1_4 +
      toReal a.c2_24 * toReal b.c1_3 +
      toReal a.c2_34 * toReal b.c1_2 +
      toReal a.c3_234 * toReal b.c0) * (z 2 * z 3 * z 4)) +
    ((toReal a.c0 * toReal b.c3_244 +
      toReal a.c1_2 * toReal b.c2_44 +
      toReal a.c1_4 * toReal b.c2_24 +
      toReal a.c2_24 * toReal b.c1_4 +
      toReal a.c2_44 * toReal b.c1_2 +
      toReal a.c3_244 * toReal b.c0) * (z 2 * z 4 * z 4) +
     (toReal a.c0 * toReal b.c3_333 +
      toReal a.c1_3 * toReal b.c2_33 +
      toReal a.c2_33 * toReal b.c1_3 +
      toReal a.c3_333 * toReal b.c0) * (z 3 * z 3 * z 3) +
     (toReal a.c0 * toReal b.c3_334 +
      toReal a.c1_3 * toReal b.c2_34 +
      toReal a.c1_4 * toReal b.c2_33 +
      toReal a.c2_33 * toReal b.c1_4 +
      toReal a.c2_34 * toReal b.c1_3 +
      toReal a.c3_334 * toReal b.c0) * (z 3 * z 3 * z 4) +
     (toReal a.c0 * toReal b.c3_344 +
      toReal a.c1_3 * toReal b.c2_44 +
      toReal a.c1_4 * toReal b.c2_34 +
      toReal a.c2_34 * toReal b.c1_4 +
      toReal a.c2_44 * toReal b.c1_3 +
      toReal a.c3_344 * toReal b.c0) * (z 3 * z 4 * z 4) +
     (toReal a.c0 * toReal b.c3_444 +
      toReal a.c1_4 * toReal b.c2_44 +
      toReal a.c2_44 * toReal b.c1_4 +
      toReal a.c3_444 * toReal b.c0) * (z 4 * z 4 * z 4)) := by
  dsimp only [TM3_5.eval0, TM3_5.eval1, TM3_5.eval2, TM3_5.eval2_0, TM3_5.eval2_1,
    TM3_5.eval2_2, TM3_5.eval3, TM3_5.eval3_0, TM3_5.eval3_1, TM3_5.eval3_2,
    TM3_5.eval3_3, TM3_5.eval3_4, TM3_5.eval3_5, TM3_5.eval3_6]
  ring

private lemma TM3_5.poly_sq_d2 (a : TM3_5) (z : Fin 5 → ℝ) :
    2 * (a.eval0 * a.eval2 z) + a.eval1 z * a.eval1 z =
    ((2 * (toReal a.c0 * toReal a.c2_00) +
      toReal a.c1_0 * toReal a.c1_0) * (z 0 * z 0) +
     (2 * (toReal a.c0 * toReal a.c2_01) +
      2 * (toReal a.c1_0 * toReal a.c1_1)) * (z 0 * z 1) +
     (2 * (toReal a.c0 * toReal a.c2_02) +
      2 * (toReal a.c1_0 * toReal a.c1_2)) * (z 0 * z 2) +
     (2 * (toReal a.c0 * toReal a.c2_03) +
      2 * (toReal a.c1_0 * toReal a.c1_3)) * (z 0 * z 3) +
     (2 * (toReal a.c0 * toReal a.c2_04) +
      2 * (toReal a.c1_0 * toReal a.c1_4)) * (z 0 * z 4)) +
    ((2 * (toReal a.c0 * toReal a.c2_11) +
      toReal a.c1_1 * toReal a.c1_1) * (z 1 * z 1) +
     (2 * (toReal a.c0 * toReal a.c2_12) +
      2 * (toReal a.c1_1 * toReal a.c1_2)) * (z 1 * z 2) +
     (2 * (toReal a.c0 * toReal a.c2_13) +
      2 * (toReal a.c1_1 * toReal a.c1_3)) * (z 1 * z 3) +
     (2 * (toReal a.c0 * toReal a.c2_14) +
      2 * (toReal a.c1_1 * toReal a.c1_4)) * (z 1 * z 4) +
     (2 * (toReal a.c0 * toReal a.c2_22) +
      toReal a.c1_2 * toReal a.c1_2) * (z 2 * z 2)) +
    ((2 * (toReal a.c0 * toReal a.c2_23) +
      2 * (toReal a.c1_2 * toReal a.c1_3)) * (z 2 * z 3) +
     (2 * (toReal a.c0 * toReal a.c2_24) +
      2 * (toReal a.c1_2 * toReal a.c1_4)) * (z 2 * z 4) +
     (2 * (toReal a.c0 * toReal a.c2_33) +
      toReal a.c1_3 * toReal a.c1_3) * (z 3 * z 3) +
     (2 * (toReal a.c0 * toReal a.c2_34) +
      2 * (toReal a.c1_3 * toReal a.c1_4)) * (z 3 * z 4) +
     (2 * (toReal a.c0 * toReal a.c2_44) +
      toReal a.c1_4 * toReal a.c1_4) * (z 4 * z 4)) := by
  dsimp only [TM3_5.eval0, TM3_5.eval1, TM3_5.eval2, TM3_5.eval2_0, TM3_5.eval2_1,
    TM3_5.eval2_2]
  ring

private lemma TM3_5.poly_sq_d3 (a : TM3_5) (z : Fin 5 → ℝ) :
    2 * (a.eval0 * a.eval3 z) + 2 * (a.eval1 z * a.eval2 z) =
    ((2 * (toReal a.c0 * toReal a.c3_000) +
      2 * (toReal a.c1_0 * toReal a.c2_00)) * (z 0 * z 0 * z 0) +
     (2 * (toReal a.c0 * toReal a.c3_001) +
      2 * (toReal a.c1_0 * toReal a.c2_01) +
      2 * (toReal a.c2_00 * toReal a.c1_1)) * (z 0 * z 0 * z 1) +
     (2 * (toReal a.c0 * toReal a.c3_002) +
      2 * (toReal a.c1_0 * toReal a.c2_02) +
      2 * (toReal a.c2_00 * toReal a.c1_2)) * (z 0 * z 0 * z 2) +
     (2 * (toReal a.c0 * toReal a.c3_003) +
      2 * (toReal a.c1_0 * toReal a.c2_03) +
      2 * (toReal a.c2_00 * toReal a.c1_3)) * (z 0 * z 0 * z 3) +
     (2 * (toReal a.c0 * toReal a.c3_004) +
      2 * (toReal a.c1_0 * toReal a.c2_04) +
      2 * (toReal a.c2_00 * toReal a.c1_4)) * (z 0 * z 0 * z 4)) +
    ((2 * (toReal a.c0 * toReal a.c3_011) +
      2 * (toReal a.c1_0 * toReal a.c2_11) +
      2 * (toReal a.c2_01 * toReal a.c1_1)) * (z 0 * z 1 * z 1) +
     (2 * (toReal a.c0 * toReal a.c3_012) +
      2 * (toReal a.c1_0 * toReal a.c2_12) +
      2 * (toReal a.c2_02 * toReal a.c1_1) +
      2 * (toReal a.c2_01 * toReal a.c1_2)) * (z 0 * z 1 * z 2) +
     (2 * (toReal a.c0 * toReal a.c3_013) +
      2 * (toReal a.c1_0 * toReal a.c2_13) +
      2 * (toReal a.c2_03 * toReal a.c1_1) +
      2 * (toReal a.c2_01 * toReal a.c1_3)) * (z 0 * z 1 * z 3) +
     (2 * (toReal a.c0 * toReal a.c3_014) +
      2 * (toReal a.c1_0 * toReal a.c2_14) +
      2 * (toReal a.c2_04 * toReal a.c1_1) +
      2 * (toReal a.c2_01 * toReal a.c1_4)) * (z 0 * z 1 * z 4) +
     (2 * (toReal a.c0 * toReal a.c3_022) +
      2 * (toReal a.c1_0 * toReal a.c2_22) +
      2 * (toReal a.c2_02 * toReal a.c1_2)) * (z 0 * z 2 * z 2)) +
    ((2 * (toReal a.c0 * toReal a.c3_023) +
      2 * (toReal a.c1_0 * toReal a.c2_23) +
      2 * (toReal a.c2_03 * toReal a.c1_2) +
      2 * (toReal a.c2_02 * toReal a.c1_3)) * (z 0 * z 2 * z 3) +
     (2 * (toReal a.c0 * toReal a.c3_024) +
      2 * (toReal a.c1_0 * toReal a.c2_24) +
      2 * (toReal a.c2_04 * toReal a.c1_2) +
      2 * (toReal a.c2_02 * toReal a.c1_4)) * (z 0 * z 2 * z 4) +
     (2 * (toReal a.c0 * toReal a.c3_033) +
      2 * (toReal a.c1_0 * toReal a.c2_33) +
      2 * (toReal a.c2_03 * toReal a.c1_3)) * (z 0 * z 3 * z 3) +
     (2 * (toReal a.c0 * toReal a.c3_034) +
      2 * (toReal a.c1_0 * toReal a.c2_34) +
      2 * (toReal a.c2_04 * toReal a.c1_3) +
      2 * (toReal a.c2_03 * toReal a.c1_4)) * (z 0 * z 3 * z 4) +
     (2 * (toReal a.c0 * toReal a.c3_044) +
      2 * (toReal a.c1_0 * toReal a.c2_44) +
      2 * (toReal a.c2_04 * toReal a.c1_4)) * (z 0 * z 4 * z 4)) +
    ((2 * (toReal a.c0 * toReal a.c3_111) +
      2 * (toReal a.c1_1 * toReal a.c2_11)) * (z 1 * z 1 * z 1) +
     (2 * (toReal a.c0 * toReal a.c3_112) +
      2 * (toReal a.c1_1 * toReal a.c2_12) +
      2 * (toReal a.c2_11 * toReal a.c1_2)) * (z 1 * z 1 * z 2) +
     (2 * (toReal a.c0 * toReal a.c3_113) +
      2 * (toReal a.c1_1 * toReal a.c2_13) +
      2 * (toReal a.c2_11 * toReal a.c1_3)) * (z 1 * z 1 * z 3) +
     (2 * (toReal a.c0 * toReal a.c3_114) +
      2 * (toReal a.c1_1 * toReal a.c2_14) +
      2 * (toReal a.c2_11 * toReal a.c1_4)) * (z 1 * z 1 * z 4) +
     (2 * (toReal a.c0 * toReal a.c3_122) +
      2 * (toReal a.c1_1 * toReal a.c2_22) +
      2 * (toReal a.c2_12 * toReal a.c1_2)) * (z 1 * z 2 * z 2)) +
    ((2 * (toReal a.c0 * toReal a.c3_123) +
      2 * (toReal a.c1_1 * toReal a.c2_23) +
      2 * (toReal a.c2_13 * toReal a.c1_2) +
      2 * (toReal a.c2_12 * toReal a.c1_3)) * (z 1 * z 2 * z 3) +
     (2 * (toReal a.c0 * toReal a.c3_124) +
      2 * (toReal a.c1_1 * toReal a.c2_24) +
      2 * (toReal a.c2_14 * toReal a.c1_2) +
      2 * (toReal a.c2_12 * toReal a.c1_4)) * (z 1 * z 2 * z 4) +
     (2 * (toReal a.c0 * toReal a.c3_133) +
      2 * (toReal a.c1_1 * toReal a.c2_33) +
      2 * (toReal a.c2_13 * toReal a.c1_3)) * (z 1 * z 3 * z 3) +
     (2 * (toReal a.c0 * toReal a.c3_134) +
      2 * (toReal a.c1_1 * toReal a.c2_34) +
      2 * (toReal a.c2_14 * toReal a.c1_3) +
      2 * (toReal a.c2_13 * toReal a.c1_4)) * (z 1 * z 3 * z 4) +
     (2 * (toReal a.c0 * toReal a.c3_144) +
      2 * (toReal a.c1_1 * toReal a.c2_44) +
      2 * (toReal a.c2_14 * toReal a.c1_4)) * (z 1 * z 4 * z 4)) +
    ((2 * (toReal a.c0 * toReal a.c3_222) +
      2 * (toReal a.c1_2 * toReal a.c2_22)) * (z 2 * z 2 * z 2) +
     (2 * (toReal a.c0 * toReal a.c3_223) +
      2 * (toReal a.c1_2 * toReal a.c2_23) +
      2 * (toReal a.c2_22 * toReal a.c1_3)) * (z 2 * z 2 * z 3) +
     (2 * (toReal a.c0 * toReal a.c3_224) +
      2 * (toReal a.c1_2 * toReal a.c2_24) +
      2 * (toReal a.c2_22 * toReal a.c1_4)) * (z 2 * z 2 * z 4) +
     (2 * (toReal a.c0 * toReal a.c3_233) +
      2 * (toReal a.c1_2 * toReal a.c2_33) +
      2 * (toReal a.c2_23 * toReal a.c1_3)) * (z 2 * z 3 * z 3) +
     (2 * (toReal a.c0 * toReal a.c3_234) +
      2 * (toReal a.c1_2 * toReal a.c2_34) +
      2 * (toReal a.c2_24 * toReal a.c1_3) +
      2 * (toReal a.c2_23 * toReal a.c1_4)) * (z 2 * z 3 * z 4)) +
    ((2 * (toReal a.c0 * toReal a.c3_244) +
      2 * (toReal a.c1_2 * toReal a.c2_44) +
      2 * (toReal a.c2_24 * toReal a.c1_4)) * (z 2 * z 4 * z 4) +
     (2 * (toReal a.c0 * toReal a.c3_333) +
      2 * (toReal a.c1_3 * toReal a.c2_33)) * (z 3 * z 3 * z 3) +
     (2 * (toReal a.c0 * toReal a.c3_334) +
      2 * (toReal a.c1_3 * toReal a.c2_34) +
      2 * (toReal a.c2_33 * toReal a.c1_4)) * (z 3 * z 3 * z 4) +
     (2 * (toReal a.c0 * toReal a.c3_344) +
      2 * (toReal a.c1_3 * toReal a.c2_44) +
      2 * (toReal a.c2_34 * toReal a.c1_4)) * (z 3 * z 4 * z 4) +
     (2 * (toReal a.c0 * toReal a.c3_444) +
      2 * (toReal a.c1_4 * toReal a.c2_44)) * (z 4 * z 4 * z 4)) := by
  dsimp only [TM3_5.eval0, TM3_5.eval1, TM3_5.eval2, TM3_5.eval2_0, TM3_5.eval2_1,
    TM3_5.eval2_2, TM3_5.eval3, TM3_5.eval3_0, TM3_5.eval3_1, TM3_5.eval3_2,
    TM3_5.eval3_3, TM3_5.eval3_4, TM3_5.eval3_5, TM3_5.eval3_6]
  ring

lemma TM3_5.mul_sound {a b : TM3_5} {f g : (Fin 5 → ℝ) → ℝ}
    (ha : a.Mem f) (hb : b.Mem g) : (a.mul b).Mem (fun z => f z * g z) := by
  unfold TM3_5.mul
  by_cases h1 : (a.ok && b.ok) = true
  · simp only [h1, ↓reduceIte]
    apply TM3_5.withCheck_mem
    intro _ _ z hz
    simp only [Bool.and_eq_true] at h1
    rcases ha h1.1 with ⟨ra, hra⟩
    rcases hb h1.2 with ⟨rb, hrb⟩
    rcases TM3_5.allInRange_split ra with ⟨ra0, ra1, ra2, ra3⟩
    rcases TM3_5.allInRange_split rb with ⟨rb0, rb1, rb2, rb3⟩
    rcases TM3_5.range1_unpack ra1 with ⟨a1_0, a1_1, a1_2, a1_3, a1_4⟩
    rcases TM3_5.range1_unpack rb1 with ⟨b1_0, b1_1, b1_2, b1_3, b1_4⟩
    rcases TM3_5.range2_0_unpack ra2 with ⟨a2_0_0, a2_0_1, a2_0_2, a2_0_3, a2_0_4⟩
    rcases TM3_5.range2_0_unpack rb2 with ⟨b2_0_0, b2_0_1, b2_0_2, b2_0_3, b2_0_4⟩
    rcases TM3_5.range2_1_unpack ra2 with ⟨a2_1_0, a2_1_1, a2_1_2, a2_1_3, a2_1_4⟩
    rcases TM3_5.range2_1_unpack rb2 with ⟨b2_1_0, b2_1_1, b2_1_2, b2_1_3, b2_1_4⟩
    rcases TM3_5.range2_2_unpack ra2 with ⟨a2_2_0, a2_2_1, a2_2_2, a2_2_3, a2_2_4⟩
    rcases TM3_5.range2_2_unpack rb2 with ⟨b2_2_0, b2_2_1, b2_2_2, b2_2_3, b2_2_4⟩
    rcases TM3_5.range3_0_unpack ra3 with ⟨a3_0_0, a3_0_1, a3_0_2, a3_0_3, a3_0_4⟩
    rcases TM3_5.range3_0_unpack rb3 with ⟨b3_0_0, b3_0_1, b3_0_2, b3_0_3, b3_0_4⟩
    rcases TM3_5.range3_1_unpack ra3 with ⟨a3_1_0, a3_1_1, a3_1_2, a3_1_3, a3_1_4⟩
    rcases TM3_5.range3_1_unpack rb3 with ⟨b3_1_0, b3_1_1, b3_1_2, b3_1_3, b3_1_4⟩
    rcases TM3_5.range3_2_unpack ra3 with ⟨a3_2_0, a3_2_1, a3_2_2, a3_2_3, a3_2_4⟩
    rcases TM3_5.range3_2_unpack rb3 with ⟨b3_2_0, b3_2_1, b3_2_2, b3_2_3, b3_2_4⟩
    rcases TM3_5.range3_3_unpack ra3 with ⟨a3_3_0, a3_3_1, a3_3_2, a3_3_3, a3_3_4⟩
    rcases TM3_5.range3_3_unpack rb3 with ⟨b3_3_0, b3_3_1, b3_3_2, b3_3_3, b3_3_4⟩
    rcases TM3_5.range3_4_unpack ra3 with ⟨a3_4_0, a3_4_1, a3_4_2, a3_4_3, a3_4_4⟩
    rcases TM3_5.range3_4_unpack rb3 with ⟨b3_4_0, b3_4_1, b3_4_2, b3_4_3, b3_4_4⟩
    rcases TM3_5.range3_5_unpack ra3 with ⟨a3_5_0, a3_5_1, a3_5_2, a3_5_3, a3_5_4⟩
    rcases TM3_5.range3_5_unpack rb3 with ⟨b3_5_0, b3_5_1, b3_5_2, b3_5_3, b3_5_4⟩
    rcases TM3_5.range3_6_unpack ra3 with ⟨a3_6_0, a3_6_1, a3_6_2, a3_6_3, a3_6_4⟩
    rcases TM3_5.range3_6_unpack rb3 with ⟨b3_6_0, b3_6_1, b3_6_2, b3_6_3, b3_6_4⟩
    set tail := rmulHi a.mag1 b.mag3 + rmulHi a.mag3 b.mag1 + rmulHi a.mag2 b.mag2 +
      rmulHi a.mag2 b.mag3 + rmulHi a.mag3 b.mag2 + rmulHi a.mag3 b.mag3
    set rem := rmulHi (a.mag0 + a.mag1 + a.mag2 + a.mag3) b.rad +
      rmulHi (b.mag0 + b.mag1 + b.mag2 + b.mag3) a.rad + rmulHi a.rad b.rad
    set p : TM3_5 := ⟨
      nmul a.c0 b.c0,
      madd2 a.c0 b.c1_0 a.c1_0 b.c0,
      madd2 a.c0 b.c1_1 a.c1_1 b.c0,
      madd2 a.c0 b.c1_2 a.c1_2 b.c0,
      madd2 a.c0 b.c1_3 a.c1_3 b.c0,
      madd2 a.c0 b.c1_4 a.c1_4 b.c0,
      madd3 a.c0 b.c2_00 a.c1_0 b.c1_0 a.c2_00 b.c0,
      madd4 a.c0 b.c2_01 a.c1_0 b.c1_1 a.c1_1 b.c1_0 a.c2_01 b.c0,
      madd4 a.c0 b.c2_02 a.c1_0 b.c1_2 a.c1_2 b.c1_0 a.c2_02 b.c0,
      madd4 a.c0 b.c2_03 a.c1_0 b.c1_3 a.c1_3 b.c1_0 a.c2_03 b.c0,
      madd4 a.c0 b.c2_04 a.c1_0 b.c1_4 a.c1_4 b.c1_0 a.c2_04 b.c0,
      madd3 a.c0 b.c2_11 a.c1_1 b.c1_1 a.c2_11 b.c0,
      madd4 a.c0 b.c2_12 a.c1_1 b.c1_2 a.c1_2 b.c1_1 a.c2_12 b.c0,
      madd4 a.c0 b.c2_13 a.c1_1 b.c1_3 a.c1_3 b.c1_1 a.c2_13 b.c0,
      madd4 a.c0 b.c2_14 a.c1_1 b.c1_4 a.c1_4 b.c1_1 a.c2_14 b.c0,
      madd3 a.c0 b.c2_22 a.c1_2 b.c1_2 a.c2_22 b.c0,
      madd4 a.c0 b.c2_23 a.c1_2 b.c1_3 a.c1_3 b.c1_2 a.c2_23 b.c0,
      madd4 a.c0 b.c2_24 a.c1_2 b.c1_4 a.c1_4 b.c1_2 a.c2_24 b.c0,
      madd3 a.c0 b.c2_33 a.c1_3 b.c1_3 a.c2_33 b.c0,
      madd4 a.c0 b.c2_34 a.c1_3 b.c1_4 a.c1_4 b.c1_3 a.c2_34 b.c0,
      madd3 a.c0 b.c2_44 a.c1_4 b.c1_4 a.c2_44 b.c0,
      madd4 a.c0 b.c3_000 a.c1_0 b.c2_00 a.c2_00 b.c1_0 a.c3_000 b.c0,
      madd6 a.c0 b.c3_001 a.c1_0 b.c2_01 a.c1_1 b.c2_00
        a.c2_00 b.c1_1 a.c2_01 b.c1_0 a.c3_001 b.c0,
      madd6 a.c0 b.c3_002 a.c1_0 b.c2_02 a.c1_2 b.c2_00
        a.c2_00 b.c1_2 a.c2_02 b.c1_0 a.c3_002 b.c0,
      madd6 a.c0 b.c3_003 a.c1_0 b.c2_03 a.c1_3 b.c2_00
        a.c2_00 b.c1_3 a.c2_03 b.c1_0 a.c3_003 b.c0,
      madd6 a.c0 b.c3_004 a.c1_0 b.c2_04 a.c1_4 b.c2_00
        a.c2_00 b.c1_4 a.c2_04 b.c1_0 a.c3_004 b.c0,
      madd6 a.c0 b.c3_011 a.c1_0 b.c2_11 a.c1_1 b.c2_01
        a.c2_01 b.c1_1 a.c2_11 b.c1_0 a.c3_011 b.c0,
      madd8 a.c0 b.c3_012 a.c1_0 b.c2_12 a.c1_1 b.c2_02 a.c1_2 b.c2_01
        a.c2_01 b.c1_2 a.c2_02 b.c1_1 a.c2_12 b.c1_0 a.c3_012 b.c0,
      madd8 a.c0 b.c3_013 a.c1_0 b.c2_13 a.c1_1 b.c2_03 a.c1_3 b.c2_01
        a.c2_01 b.c1_3 a.c2_03 b.c1_1 a.c2_13 b.c1_0 a.c3_013 b.c0,
      madd8 a.c0 b.c3_014 a.c1_0 b.c2_14 a.c1_1 b.c2_04 a.c1_4 b.c2_01
        a.c2_01 b.c1_4 a.c2_04 b.c1_1 a.c2_14 b.c1_0 a.c3_014 b.c0,
      madd6 a.c0 b.c3_022 a.c1_0 b.c2_22 a.c1_2 b.c2_02
        a.c2_02 b.c1_2 a.c2_22 b.c1_0 a.c3_022 b.c0,
      madd8 a.c0 b.c3_023 a.c1_0 b.c2_23 a.c1_2 b.c2_03 a.c1_3 b.c2_02
        a.c2_02 b.c1_3 a.c2_03 b.c1_2 a.c2_23 b.c1_0 a.c3_023 b.c0,
      madd8 a.c0 b.c3_024 a.c1_0 b.c2_24 a.c1_2 b.c2_04 a.c1_4 b.c2_02
        a.c2_02 b.c1_4 a.c2_04 b.c1_2 a.c2_24 b.c1_0 a.c3_024 b.c0,
      madd6 a.c0 b.c3_033 a.c1_0 b.c2_33 a.c1_3 b.c2_03
        a.c2_03 b.c1_3 a.c2_33 b.c1_0 a.c3_033 b.c0,
      madd8 a.c0 b.c3_034 a.c1_0 b.c2_34 a.c1_3 b.c2_04 a.c1_4 b.c2_03
        a.c2_03 b.c1_4 a.c2_04 b.c1_3 a.c2_34 b.c1_0 a.c3_034 b.c0,
      madd6 a.c0 b.c3_044 a.c1_0 b.c2_44 a.c1_4 b.c2_04
        a.c2_04 b.c1_4 a.c2_44 b.c1_0 a.c3_044 b.c0,
      madd4 a.c0 b.c3_111 a.c1_1 b.c2_11 a.c2_11 b.c1_1 a.c3_111 b.c0,
      madd6 a.c0 b.c3_112 a.c1_1 b.c2_12 a.c1_2 b.c2_11
        a.c2_11 b.c1_2 a.c2_12 b.c1_1 a.c3_112 b.c0,
      madd6 a.c0 b.c3_113 a.c1_1 b.c2_13 a.c1_3 b.c2_11
        a.c2_11 b.c1_3 a.c2_13 b.c1_1 a.c3_113 b.c0,
      madd6 a.c0 b.c3_114 a.c1_1 b.c2_14 a.c1_4 b.c2_11
        a.c2_11 b.c1_4 a.c2_14 b.c1_1 a.c3_114 b.c0,
      madd6 a.c0 b.c3_122 a.c1_1 b.c2_22 a.c1_2 b.c2_12
        a.c2_12 b.c1_2 a.c2_22 b.c1_1 a.c3_122 b.c0,
      madd8 a.c0 b.c3_123 a.c1_1 b.c2_23 a.c1_2 b.c2_13 a.c1_3 b.c2_12
        a.c2_12 b.c1_3 a.c2_13 b.c1_2 a.c2_23 b.c1_1 a.c3_123 b.c0,
      madd8 a.c0 b.c3_124 a.c1_1 b.c2_24 a.c1_2 b.c2_14 a.c1_4 b.c2_12
        a.c2_12 b.c1_4 a.c2_14 b.c1_2 a.c2_24 b.c1_1 a.c3_124 b.c0,
      madd6 a.c0 b.c3_133 a.c1_1 b.c2_33 a.c1_3 b.c2_13
        a.c2_13 b.c1_3 a.c2_33 b.c1_1 a.c3_133 b.c0,
      madd8 a.c0 b.c3_134 a.c1_1 b.c2_34 a.c1_3 b.c2_14 a.c1_4 b.c2_13
        a.c2_13 b.c1_4 a.c2_14 b.c1_3 a.c2_34 b.c1_1 a.c3_134 b.c0,
      madd6 a.c0 b.c3_144 a.c1_1 b.c2_44 a.c1_4 b.c2_14
        a.c2_14 b.c1_4 a.c2_44 b.c1_1 a.c3_144 b.c0,
      madd4 a.c0 b.c3_222 a.c1_2 b.c2_22 a.c2_22 b.c1_2 a.c3_222 b.c0,
      madd6 a.c0 b.c3_223 a.c1_2 b.c2_23 a.c1_3 b.c2_22
        a.c2_22 b.c1_3 a.c2_23 b.c1_2 a.c3_223 b.c0,
      madd6 a.c0 b.c3_224 a.c1_2 b.c2_24 a.c1_4 b.c2_22
        a.c2_22 b.c1_4 a.c2_24 b.c1_2 a.c3_224 b.c0,
      madd6 a.c0 b.c3_233 a.c1_2 b.c2_33 a.c1_3 b.c2_23
        a.c2_23 b.c1_3 a.c2_33 b.c1_2 a.c3_233 b.c0,
      madd8 a.c0 b.c3_234 a.c1_2 b.c2_34 a.c1_3 b.c2_24 a.c1_4 b.c2_23
        a.c2_23 b.c1_4 a.c2_24 b.c1_3 a.c2_34 b.c1_2 a.c3_234 b.c0,
      madd6 a.c0 b.c3_244 a.c1_2 b.c2_44 a.c1_4 b.c2_24
        a.c2_24 b.c1_4 a.c2_44 b.c1_2 a.c3_244 b.c0,
      madd4 a.c0 b.c3_333 a.c1_3 b.c2_33 a.c2_33 b.c1_3 a.c3_333 b.c0,
      madd6 a.c0 b.c3_334 a.c1_3 b.c2_34 a.c1_4 b.c2_33
        a.c2_33 b.c1_4 a.c2_34 b.c1_3 a.c3_334 b.c0,
      madd6 a.c0 b.c3_344 a.c1_3 b.c2_44 a.c1_4 b.c2_34
        a.c2_34 b.c1_4 a.c2_44 b.c1_3 a.c3_344 b.c0,
      madd4 a.c0 b.c3_444 a.c1_4 b.c2_44 a.c2_44 b.c1_4 a.c3_444 b.c0,
      tail + rem + 286, true⟩
    have hd0 : |p.eval0 - a.eval0 * b.eval0| ≤ radReal 1 := (nmul_props ra0 rb0).2
    have hd1 : |p.eval1 z - (a.eval0 * b.eval1 z + a.eval1 z * b.eval0)| ≤ radReal 10 := by
      have hid : a.eval0 * b.eval1 z + a.eval1 z * b.eval0 =
          (toReal a.c0 * toReal b.c1_0 +
          toReal a.c1_0 * toReal b.c0) * z 0 +
          (toReal a.c0 * toReal b.c1_1 +
          toReal a.c1_1 * toReal b.c0) * z 1 +
          (toReal a.c0 * toReal b.c1_2 +
          toReal a.c1_2 * toReal b.c0) * z 2 +
          (toReal a.c0 * toReal b.c1_3 +
          toReal a.c1_3 * toReal b.c0) * z 3 +
          (toReal a.c0 * toReal b.c1_4 +
          toReal a.c1_4 * toReal b.c0) * z 4 := by
        dsimp only [TM3_5.eval0, TM3_5.eval1]; ring
      rw [hid]; dsimp only [p, TM3_5.eval1]; exact chunk5_err_sum rfl
        (madd2_props ra0 b1_0 a1_0 rb0).2
        (madd2_props ra0 b1_1 a1_1 rb0).2
        (madd2_props ra0 b1_2 a1_2 rb0).2
        (madd2_props ra0 b1_3 a1_3 rb0).2
        (madd2_props ra0 b1_4 a1_4 rb0).2
        (hz 0) (hz 1) (hz 2) (hz 3) (hz 4)
    have hd2_0 : |p.eval2_0 z - (
        (toReal a.c0 * toReal b.c2_00 +
          toReal a.c1_0 * toReal b.c1_0 +
          toReal a.c2_00 * toReal b.c0) * (z 0 * z 0) +
        (toReal a.c0 * toReal b.c2_01 +
          toReal a.c1_0 * toReal b.c1_1 +
          toReal a.c1_1 * toReal b.c1_0 +
          toReal a.c2_01 * toReal b.c0) * (z 0 * z 1) +
        (toReal a.c0 * toReal b.c2_02 +
          toReal a.c1_0 * toReal b.c1_2 +
          toReal a.c1_2 * toReal b.c1_0 +
          toReal a.c2_02 * toReal b.c0) * (z 0 * z 2) +
        (toReal a.c0 * toReal b.c2_03 +
          toReal a.c1_0 * toReal b.c1_3 +
          toReal a.c1_3 * toReal b.c1_0 +
          toReal a.c2_03 * toReal b.c0) * (z 0 * z 3) +
        (toReal a.c0 * toReal b.c2_04 +
          toReal a.c1_0 * toReal b.c1_4 +
          toReal a.c1_4 * toReal b.c1_0 +
          toReal a.c2_04 * toReal b.c0) * (z 0 * z 4))| ≤
        radReal 19 := by
      dsimp only [p, TM3_5.eval2_0]; exact chunk5_err_sum rfl
        (madd3_props ra0 b2_0_0 a1_0 b1_0 a2_0_0 rb0).2
        (madd4_props ra0 b2_0_1 a1_0 b1_1 a1_1 b1_0 a2_0_1 rb0).2
        (madd4_props ra0 b2_0_2 a1_0 b1_2 a1_2 b1_0 a2_0_2 rb0).2
        (madd4_props ra0 b2_0_3 a1_0 b1_3 a1_3 b1_0 a2_0_3 rb0).2
        (madd4_props ra0 b2_0_4 a1_0 b1_4 a1_4 b1_0 a2_0_4 rb0).2
        (abs_mul2_one (hz 0) (hz 0)) (abs_mul2_one (hz 0) (hz 1))
        (abs_mul2_one (hz 0) (hz 2)) (abs_mul2_one (hz 0) (hz 3)) (abs_mul2_one (hz 0) (hz 4))
    have hd2_1 : |p.eval2_1 z - (
        (toReal a.c0 * toReal b.c2_11 +
          toReal a.c1_1 * toReal b.c1_1 +
          toReal a.c2_11 * toReal b.c0) * (z 1 * z 1) +
        (toReal a.c0 * toReal b.c2_12 +
          toReal a.c1_1 * toReal b.c1_2 +
          toReal a.c1_2 * toReal b.c1_1 +
          toReal a.c2_12 * toReal b.c0) * (z 1 * z 2) +
        (toReal a.c0 * toReal b.c2_13 +
          toReal a.c1_1 * toReal b.c1_3 +
          toReal a.c1_3 * toReal b.c1_1 +
          toReal a.c2_13 * toReal b.c0) * (z 1 * z 3) +
        (toReal a.c0 * toReal b.c2_14 +
          toReal a.c1_1 * toReal b.c1_4 +
          toReal a.c1_4 * toReal b.c1_1 +
          toReal a.c2_14 * toReal b.c0) * (z 1 * z 4) +
        (toReal a.c0 * toReal b.c2_22 +
          toReal a.c1_2 * toReal b.c1_2 +
          toReal a.c2_22 * toReal b.c0) * (z 2 * z 2))| ≤
        radReal 18 := by
      dsimp only [p, TM3_5.eval2_1]; exact chunk5_err_sum rfl
        (madd3_props ra0 b2_1_0 a1_1 b1_1 a2_1_0 rb0).2
        (madd4_props ra0 b2_1_1 a1_1 b1_2 a1_2 b1_1 a2_1_1 rb0).2
        (madd4_props ra0 b2_1_2 a1_1 b1_3 a1_3 b1_1 a2_1_2 rb0).2
        (madd4_props ra0 b2_1_3 a1_1 b1_4 a1_4 b1_1 a2_1_3 rb0).2
        (madd3_props ra0 b2_1_4 a1_2 b1_2 a2_1_4 rb0).2
        (abs_mul2_one (hz 1) (hz 1)) (abs_mul2_one (hz 1) (hz 2))
        (abs_mul2_one (hz 1) (hz 3)) (abs_mul2_one (hz 1) (hz 4)) (abs_mul2_one (hz 2) (hz 2))
    have hd2_2 : |p.eval2_2 z - (
        (toReal a.c0 * toReal b.c2_23 +
          toReal a.c1_2 * toReal b.c1_3 +
          toReal a.c1_3 * toReal b.c1_2 +
          toReal a.c2_23 * toReal b.c0) * (z 2 * z 3) +
        (toReal a.c0 * toReal b.c2_24 +
          toReal a.c1_2 * toReal b.c1_4 +
          toReal a.c1_4 * toReal b.c1_2 +
          toReal a.c2_24 * toReal b.c0) * (z 2 * z 4) +
        (toReal a.c0 * toReal b.c2_33 +
          toReal a.c1_3 * toReal b.c1_3 +
          toReal a.c2_33 * toReal b.c0) * (z 3 * z 3) +
        (toReal a.c0 * toReal b.c2_34 +
          toReal a.c1_3 * toReal b.c1_4 +
          toReal a.c1_4 * toReal b.c1_3 +
          toReal a.c2_34 * toReal b.c0) * (z 3 * z 4) +
        (toReal a.c0 * toReal b.c2_44 +
          toReal a.c1_4 * toReal b.c1_4 +
          toReal a.c2_44 * toReal b.c0) * (z 4 * z 4))| ≤
        radReal 18 := by
      dsimp only [p, TM3_5.eval2_2]; exact chunk5_err_sum rfl
        (madd4_props ra0 b2_2_0 a1_2 b1_3 a1_3 b1_2 a2_2_0 rb0).2
        (madd4_props ra0 b2_2_1 a1_2 b1_4 a1_4 b1_2 a2_2_1 rb0).2
        (madd3_props ra0 b2_2_2 a1_3 b1_3 a2_2_2 rb0).2
        (madd4_props ra0 b2_2_3 a1_3 b1_4 a1_4 b1_3 a2_2_3 rb0).2
        (madd3_props ra0 b2_2_4 a1_4 b1_4 a2_2_4 rb0).2
        (abs_mul2_one (hz 2) (hz 3)) (abs_mul2_one (hz 2) (hz 4))
        (abs_mul2_one (hz 3) (hz 3)) (abs_mul2_one (hz 3) (hz 4)) (abs_mul2_one (hz 4) (hz 4))
    have hd2 : |p.eval2 z - (a.eval0 * b.eval2 z + a.eval1 z * b.eval1 z +
        a.eval2 z * b.eval0)| ≤ radReal 55 := by
      rw [TM3_5.poly_mul_d2]
      have h55 : radReal 19 + radReal 18 + radReal 18 = radReal 55 := by
        simp only [← radReal_add]
      set t2_0 :=
        (toReal a.c0 * toReal b.c2_00 +
          toReal a.c1_0 * toReal b.c1_0 +
          toReal a.c2_00 * toReal b.c0) * (z 0 * z 0) +
        (toReal a.c0 * toReal b.c2_01 +
          toReal a.c1_0 * toReal b.c1_1 +
          toReal a.c1_1 * toReal b.c1_0 +
          toReal a.c2_01 * toReal b.c0) * (z 0 * z 1) +
        (toReal a.c0 * toReal b.c2_02 +
          toReal a.c1_0 * toReal b.c1_2 +
          toReal a.c1_2 * toReal b.c1_0 +
          toReal a.c2_02 * toReal b.c0) * (z 0 * z 2) +
        (toReal a.c0 * toReal b.c2_03 +
          toReal a.c1_0 * toReal b.c1_3 +
          toReal a.c1_3 * toReal b.c1_0 +
          toReal a.c2_03 * toReal b.c0) * (z 0 * z 3) +
        (toReal a.c0 * toReal b.c2_04 +
          toReal a.c1_0 * toReal b.c1_4 +
          toReal a.c1_4 * toReal b.c1_0 +
          toReal a.c2_04 * toReal b.c0) * (z 0 * z 4)
      set t2_1 :=
        (toReal a.c0 * toReal b.c2_11 +
          toReal a.c1_1 * toReal b.c1_1 +
          toReal a.c2_11 * toReal b.c0) * (z 1 * z 1) +
        (toReal a.c0 * toReal b.c2_12 +
          toReal a.c1_1 * toReal b.c1_2 +
          toReal a.c1_2 * toReal b.c1_1 +
          toReal a.c2_12 * toReal b.c0) * (z 1 * z 2) +
        (toReal a.c0 * toReal b.c2_13 +
          toReal a.c1_1 * toReal b.c1_3 +
          toReal a.c1_3 * toReal b.c1_1 +
          toReal a.c2_13 * toReal b.c0) * (z 1 * z 3) +
        (toReal a.c0 * toReal b.c2_14 +
          toReal a.c1_1 * toReal b.c1_4 +
          toReal a.c1_4 * toReal b.c1_1 +
          toReal a.c2_14 * toReal b.c0) * (z 1 * z 4) +
        (toReal a.c0 * toReal b.c2_22 +
          toReal a.c1_2 * toReal b.c1_2 +
          toReal a.c2_22 * toReal b.c0) * (z 2 * z 2)
      set t2_2 :=
        (toReal a.c0 * toReal b.c2_23 +
          toReal a.c1_2 * toReal b.c1_3 +
          toReal a.c1_3 * toReal b.c1_2 +
          toReal a.c2_23 * toReal b.c0) * (z 2 * z 3) +
        (toReal a.c0 * toReal b.c2_24 +
          toReal a.c1_2 * toReal b.c1_4 +
          toReal a.c1_4 * toReal b.c1_2 +
          toReal a.c2_24 * toReal b.c0) * (z 2 * z 4) +
        (toReal a.c0 * toReal b.c2_33 +
          toReal a.c1_3 * toReal b.c1_3 +
          toReal a.c2_33 * toReal b.c0) * (z 3 * z 3) +
        (toReal a.c0 * toReal b.c2_34 +
          toReal a.c1_3 * toReal b.c1_4 +
          toReal a.c1_4 * toReal b.c1_3 +
          toReal a.c2_34 * toReal b.c0) * (z 3 * z 4) +
        (toReal a.c0 * toReal b.c2_44 +
          toReal a.c1_4 * toReal b.c1_4 +
          toReal a.c2_44 * toReal b.c0) * (z 4 * z 4)
      have hsp : p.eval2 z - (t2_0 + t2_1 + t2_2) =
          (p.eval2_0 z - t2_0) + (p.eval2_1 z - t2_1) + (p.eval2_2 z - t2_2) := by
        dsimp only [TM3_5.eval2]; ring
      have s1 := abs_add_le ((p.eval2_0 z - t2_0) + (p.eval2_1 z - t2_1)) (p.eval2_2 z - t2_2)
      have s2 := abs_add_le (p.eval2_0 z - t2_0) (p.eval2_1 z - t2_1)
      rw [hsp]; linarith only [s1, s2, hd2_0, hd2_1, hd2_2, h55]
    have hd3_0 : |p.eval3_0 z - (
        (toReal a.c0 * toReal b.c3_000 +
          toReal a.c1_0 * toReal b.c2_00 +
          toReal a.c2_00 * toReal b.c1_0 +
          toReal a.c3_000 * toReal b.c0) * (z 0 * z 0 * z 0) +
        (toReal a.c0 * toReal b.c3_001 +
          toReal a.c1_0 * toReal b.c2_01 +
          toReal a.c1_1 * toReal b.c2_00 +
          toReal a.c2_00 * toReal b.c1_1 +
          toReal a.c2_01 * toReal b.c1_0 +
          toReal a.c3_001 * toReal b.c0) * (z 0 * z 0 * z 1) +
        (toReal a.c0 * toReal b.c3_002 +
          toReal a.c1_0 * toReal b.c2_02 +
          toReal a.c1_2 * toReal b.c2_00 +
          toReal a.c2_00 * toReal b.c1_2 +
          toReal a.c2_02 * toReal b.c1_0 +
          toReal a.c3_002 * toReal b.c0) * (z 0 * z 0 * z 2) +
        (toReal a.c0 * toReal b.c3_003 +
          toReal a.c1_0 * toReal b.c2_03 +
          toReal a.c1_3 * toReal b.c2_00 +
          toReal a.c2_00 * toReal b.c1_3 +
          toReal a.c2_03 * toReal b.c1_0 +
          toReal a.c3_003 * toReal b.c0) * (z 0 * z 0 * z 3) +
        (toReal a.c0 * toReal b.c3_004 +
          toReal a.c1_0 * toReal b.c2_04 +
          toReal a.c1_4 * toReal b.c2_00 +
          toReal a.c2_00 * toReal b.c1_4 +
          toReal a.c2_04 * toReal b.c1_0 +
          toReal a.c3_004 * toReal b.c0) * (z 0 * z 0 * z 4))| ≤
        radReal 28 := by
      dsimp only [p, TM3_5.eval3_0]; exact chunk5_err_sum rfl
        (madd4_props ra0 b3_0_0 a1_0 b2_0_0 a2_0_0 b1_0 a3_0_0 rb0).2
        (madd6_props ra0 b3_0_1 a1_0 b2_0_1 a1_1 b2_0_0 a2_0_0 b1_1 a2_0_1 b1_0 a3_0_1 rb0).2
        (madd6_props ra0 b3_0_2 a1_0 b2_0_2 a1_2 b2_0_0 a2_0_0 b1_2 a2_0_2 b1_0 a3_0_2 rb0).2
        (madd6_props ra0 b3_0_3 a1_0 b2_0_3 a1_3 b2_0_0 a2_0_0 b1_3 a2_0_3 b1_0 a3_0_3 rb0).2
        (madd6_props ra0 b3_0_4 a1_0 b2_0_4 a1_4 b2_0_0 a2_0_0 b1_4 a2_0_4 b1_0 a3_0_4 rb0).2
        (abs_mul3_one (hz 0) (hz 0) (hz 0)) (abs_mul3_one (hz 0) (hz 0) (hz 1))
        (abs_mul3_one (hz 0) (hz 0) (hz 2)) (abs_mul3_one (hz 0) (hz 0) (hz 3))
        (abs_mul3_one (hz 0) (hz 0) (hz 4))
    have hd3_1 : |p.eval3_1 z - (
        (toReal a.c0 * toReal b.c3_011 +
          toReal a.c1_0 * toReal b.c2_11 +
          toReal a.c1_1 * toReal b.c2_01 +
          toReal a.c2_01 * toReal b.c1_1 +
          toReal a.c2_11 * toReal b.c1_0 +
          toReal a.c3_011 * toReal b.c0) * (z 0 * z 1 * z 1) +
        (toReal a.c0 * toReal b.c3_012 +
          toReal a.c1_0 * toReal b.c2_12 +
          toReal a.c1_1 * toReal b.c2_02 +
          toReal a.c1_2 * toReal b.c2_01 +
          toReal a.c2_01 * toReal b.c1_2 +
          toReal a.c2_02 * toReal b.c1_1 +
          toReal a.c2_12 * toReal b.c1_0 +
          toReal a.c3_012 * toReal b.c0) * (z 0 * z 1 * z 2) +
        (toReal a.c0 * toReal b.c3_013 +
          toReal a.c1_0 * toReal b.c2_13 +
          toReal a.c1_1 * toReal b.c2_03 +
          toReal a.c1_3 * toReal b.c2_01 +
          toReal a.c2_01 * toReal b.c1_3 +
          toReal a.c2_03 * toReal b.c1_1 +
          toReal a.c2_13 * toReal b.c1_0 +
          toReal a.c3_013 * toReal b.c0) * (z 0 * z 1 * z 3) +
        (toReal a.c0 * toReal b.c3_014 +
          toReal a.c1_0 * toReal b.c2_14 +
          toReal a.c1_1 * toReal b.c2_04 +
          toReal a.c1_4 * toReal b.c2_01 +
          toReal a.c2_01 * toReal b.c1_4 +
          toReal a.c2_04 * toReal b.c1_1 +
          toReal a.c2_14 * toReal b.c1_0 +
          toReal a.c3_014 * toReal b.c0) * (z 0 * z 1 * z 4) +
        (toReal a.c0 * toReal b.c3_022 +
          toReal a.c1_0 * toReal b.c2_22 +
          toReal a.c1_2 * toReal b.c2_02 +
          toReal a.c2_02 * toReal b.c1_2 +
          toReal a.c2_22 * toReal b.c1_0 +
          toReal a.c3_022 * toReal b.c0) * (z 0 * z 2 * z 2))| ≤
        radReal 36 := by
      dsimp only [p, TM3_5.eval3_1]; exact chunk5_err_sum rfl
        (madd6_props ra0 b3_1_0 a1_0 b2_1_0 a1_1 b2_0_1 a2_0_1 b1_1 a2_1_0 b1_0 a3_1_0 rb0).2
        (madd8_props ra0 b3_1_1 a1_0 b2_1_1 a1_1 b2_0_2 a1_2 b2_0_1
          a2_0_1 b1_2 a2_0_2 b1_1 a2_1_1 b1_0 a3_1_1 rb0).2
        (madd8_props ra0 b3_1_2 a1_0 b2_1_2 a1_1 b2_0_3 a1_3 b2_0_1
          a2_0_1 b1_3 a2_0_3 b1_1 a2_1_2 b1_0 a3_1_2 rb0).2
        (madd8_props ra0 b3_1_3 a1_0 b2_1_3 a1_1 b2_0_4 a1_4 b2_0_1
          a2_0_1 b1_4 a2_0_4 b1_1 a2_1_3 b1_0 a3_1_3 rb0).2
        (madd6_props ra0 b3_1_4 a1_0 b2_1_4 a1_2 b2_0_2 a2_0_2 b1_2 a2_1_4 b1_0 a3_1_4 rb0).2
        (abs_mul3_one (hz 0) (hz 1) (hz 1)) (abs_mul3_one (hz 0) (hz 1) (hz 2))
        (abs_mul3_one (hz 0) (hz 1) (hz 3)) (abs_mul3_one (hz 0) (hz 1) (hz 4))
        (abs_mul3_one (hz 0) (hz 2) (hz 2))
    have hd3_2 : |p.eval3_2 z - (
        (toReal a.c0 * toReal b.c3_023 +
          toReal a.c1_0 * toReal b.c2_23 +
          toReal a.c1_2 * toReal b.c2_03 +
          toReal a.c1_3 * toReal b.c2_02 +
          toReal a.c2_02 * toReal b.c1_3 +
          toReal a.c2_03 * toReal b.c1_2 +
          toReal a.c2_23 * toReal b.c1_0 +
          toReal a.c3_023 * toReal b.c0) * (z 0 * z 2 * z 3) +
        (toReal a.c0 * toReal b.c3_024 +
          toReal a.c1_0 * toReal b.c2_24 +
          toReal a.c1_2 * toReal b.c2_04 +
          toReal a.c1_4 * toReal b.c2_02 +
          toReal a.c2_02 * toReal b.c1_4 +
          toReal a.c2_04 * toReal b.c1_2 +
          toReal a.c2_24 * toReal b.c1_0 +
          toReal a.c3_024 * toReal b.c0) * (z 0 * z 2 * z 4) +
        (toReal a.c0 * toReal b.c3_033 +
          toReal a.c1_0 * toReal b.c2_33 +
          toReal a.c1_3 * toReal b.c2_03 +
          toReal a.c2_03 * toReal b.c1_3 +
          toReal a.c2_33 * toReal b.c1_0 +
          toReal a.c3_033 * toReal b.c0) * (z 0 * z 3 * z 3) +
        (toReal a.c0 * toReal b.c3_034 +
          toReal a.c1_0 * toReal b.c2_34 +
          toReal a.c1_3 * toReal b.c2_04 +
          toReal a.c1_4 * toReal b.c2_03 +
          toReal a.c2_03 * toReal b.c1_4 +
          toReal a.c2_04 * toReal b.c1_3 +
          toReal a.c2_34 * toReal b.c1_0 +
          toReal a.c3_034 * toReal b.c0) * (z 0 * z 3 * z 4) +
        (toReal a.c0 * toReal b.c3_044 +
          toReal a.c1_0 * toReal b.c2_44 +
          toReal a.c1_4 * toReal b.c2_04 +
          toReal a.c2_04 * toReal b.c1_4 +
          toReal a.c2_44 * toReal b.c1_0 +
          toReal a.c3_044 * toReal b.c0) * (z 0 * z 4 * z 4))| ≤
        radReal 36 := by
      dsimp only [p, TM3_5.eval3_2]; exact chunk5_err_sum rfl
        (madd8_props ra0 b3_2_0 a1_0 b2_2_0 a1_2 b2_0_3 a1_3 b2_0_2
          a2_0_2 b1_3 a2_0_3 b1_2 a2_2_0 b1_0 a3_2_0 rb0).2
        (madd8_props ra0 b3_2_1 a1_0 b2_2_1 a1_2 b2_0_4 a1_4 b2_0_2
          a2_0_2 b1_4 a2_0_4 b1_2 a2_2_1 b1_0 a3_2_1 rb0).2
        (madd6_props ra0 b3_2_2 a1_0 b2_2_2 a1_3 b2_0_3 a2_0_3 b1_3 a2_2_2 b1_0 a3_2_2 rb0).2
        (madd8_props ra0 b3_2_3 a1_0 b2_2_3 a1_3 b2_0_4 a1_4 b2_0_3
          a2_0_3 b1_4 a2_0_4 b1_3 a2_2_3 b1_0 a3_2_3 rb0).2
        (madd6_props ra0 b3_2_4 a1_0 b2_2_4 a1_4 b2_0_4 a2_0_4 b1_4 a2_2_4 b1_0 a3_2_4 rb0).2
        (abs_mul3_one (hz 0) (hz 2) (hz 3)) (abs_mul3_one (hz 0) (hz 2) (hz 4))
        (abs_mul3_one (hz 0) (hz 3) (hz 3)) (abs_mul3_one (hz 0) (hz 3) (hz 4))
        (abs_mul3_one (hz 0) (hz 4) (hz 4))
    have hd3_3 : |p.eval3_3 z - (
        (toReal a.c0 * toReal b.c3_111 +
          toReal a.c1_1 * toReal b.c2_11 +
          toReal a.c2_11 * toReal b.c1_1 +
          toReal a.c3_111 * toReal b.c0) * (z 1 * z 1 * z 1) +
        (toReal a.c0 * toReal b.c3_112 +
          toReal a.c1_1 * toReal b.c2_12 +
          toReal a.c1_2 * toReal b.c2_11 +
          toReal a.c2_11 * toReal b.c1_2 +
          toReal a.c2_12 * toReal b.c1_1 +
          toReal a.c3_112 * toReal b.c0) * (z 1 * z 1 * z 2) +
        (toReal a.c0 * toReal b.c3_113 +
          toReal a.c1_1 * toReal b.c2_13 +
          toReal a.c1_3 * toReal b.c2_11 +
          toReal a.c2_11 * toReal b.c1_3 +
          toReal a.c2_13 * toReal b.c1_1 +
          toReal a.c3_113 * toReal b.c0) * (z 1 * z 1 * z 3) +
        (toReal a.c0 * toReal b.c3_114 +
          toReal a.c1_1 * toReal b.c2_14 +
          toReal a.c1_4 * toReal b.c2_11 +
          toReal a.c2_11 * toReal b.c1_4 +
          toReal a.c2_14 * toReal b.c1_1 +
          toReal a.c3_114 * toReal b.c0) * (z 1 * z 1 * z 4) +
        (toReal a.c0 * toReal b.c3_122 +
          toReal a.c1_1 * toReal b.c2_22 +
          toReal a.c1_2 * toReal b.c2_12 +
          toReal a.c2_12 * toReal b.c1_2 +
          toReal a.c2_22 * toReal b.c1_1 +
          toReal a.c3_122 * toReal b.c0) * (z 1 * z 2 * z 2))| ≤
        radReal 28 := by
      dsimp only [p, TM3_5.eval3_3]; exact chunk5_err_sum rfl
        (madd4_props ra0 b3_3_0 a1_1 b2_1_0 a2_1_0 b1_1 a3_3_0 rb0).2
        (madd6_props ra0 b3_3_1 a1_1 b2_1_1 a1_2 b2_1_0 a2_1_0 b1_2 a2_1_1 b1_1 a3_3_1 rb0).2
        (madd6_props ra0 b3_3_2 a1_1 b2_1_2 a1_3 b2_1_0 a2_1_0 b1_3 a2_1_2 b1_1 a3_3_2 rb0).2
        (madd6_props ra0 b3_3_3 a1_1 b2_1_3 a1_4 b2_1_0 a2_1_0 b1_4 a2_1_3 b1_1 a3_3_3 rb0).2
        (madd6_props ra0 b3_3_4 a1_1 b2_1_4 a1_2 b2_1_1 a2_1_1 b1_2 a2_1_4 b1_1 a3_3_4 rb0).2
        (abs_mul3_one (hz 1) (hz 1) (hz 1)) (abs_mul3_one (hz 1) (hz 1) (hz 2))
        (abs_mul3_one (hz 1) (hz 1) (hz 3)) (abs_mul3_one (hz 1) (hz 1) (hz 4))
        (abs_mul3_one (hz 1) (hz 2) (hz 2))
    have hd3_4 : |p.eval3_4 z - (
        (toReal a.c0 * toReal b.c3_123 +
          toReal a.c1_1 * toReal b.c2_23 +
          toReal a.c1_2 * toReal b.c2_13 +
          toReal a.c1_3 * toReal b.c2_12 +
          toReal a.c2_12 * toReal b.c1_3 +
          toReal a.c2_13 * toReal b.c1_2 +
          toReal a.c2_23 * toReal b.c1_1 +
          toReal a.c3_123 * toReal b.c0) * (z 1 * z 2 * z 3) +
        (toReal a.c0 * toReal b.c3_124 +
          toReal a.c1_1 * toReal b.c2_24 +
          toReal a.c1_2 * toReal b.c2_14 +
          toReal a.c1_4 * toReal b.c2_12 +
          toReal a.c2_12 * toReal b.c1_4 +
          toReal a.c2_14 * toReal b.c1_2 +
          toReal a.c2_24 * toReal b.c1_1 +
          toReal a.c3_124 * toReal b.c0) * (z 1 * z 2 * z 4) +
        (toReal a.c0 * toReal b.c3_133 +
          toReal a.c1_1 * toReal b.c2_33 +
          toReal a.c1_3 * toReal b.c2_13 +
          toReal a.c2_13 * toReal b.c1_3 +
          toReal a.c2_33 * toReal b.c1_1 +
          toReal a.c3_133 * toReal b.c0) * (z 1 * z 3 * z 3) +
        (toReal a.c0 * toReal b.c3_134 +
          toReal a.c1_1 * toReal b.c2_34 +
          toReal a.c1_3 * toReal b.c2_14 +
          toReal a.c1_4 * toReal b.c2_13 +
          toReal a.c2_13 * toReal b.c1_4 +
          toReal a.c2_14 * toReal b.c1_3 +
          toReal a.c2_34 * toReal b.c1_1 +
          toReal a.c3_134 * toReal b.c0) * (z 1 * z 3 * z 4) +
        (toReal a.c0 * toReal b.c3_144 +
          toReal a.c1_1 * toReal b.c2_44 +
          toReal a.c1_4 * toReal b.c2_14 +
          toReal a.c2_14 * toReal b.c1_4 +
          toReal a.c2_44 * toReal b.c1_1 +
          toReal a.c3_144 * toReal b.c0) * (z 1 * z 4 * z 4))| ≤
        radReal 36 := by
      dsimp only [p, TM3_5.eval3_4]; exact chunk5_err_sum rfl
        (madd8_props ra0 b3_4_0 a1_1 b2_2_0 a1_2 b2_1_2 a1_3 b2_1_1
          a2_1_1 b1_3 a2_1_2 b1_2 a2_2_0 b1_1 a3_4_0 rb0).2
        (madd8_props ra0 b3_4_1 a1_1 b2_2_1 a1_2 b2_1_3 a1_4 b2_1_1
          a2_1_1 b1_4 a2_1_3 b1_2 a2_2_1 b1_1 a3_4_1 rb0).2
        (madd6_props ra0 b3_4_2 a1_1 b2_2_2 a1_3 b2_1_2 a2_1_2 b1_3 a2_2_2 b1_1 a3_4_2 rb0).2
        (madd8_props ra0 b3_4_3 a1_1 b2_2_3 a1_3 b2_1_3 a1_4 b2_1_2
          a2_1_2 b1_4 a2_1_3 b1_3 a2_2_3 b1_1 a3_4_3 rb0).2
        (madd6_props ra0 b3_4_4 a1_1 b2_2_4 a1_4 b2_1_3 a2_1_3 b1_4 a2_2_4 b1_1 a3_4_4 rb0).2
        (abs_mul3_one (hz 1) (hz 2) (hz 3)) (abs_mul3_one (hz 1) (hz 2) (hz 4))
        (abs_mul3_one (hz 1) (hz 3) (hz 3)) (abs_mul3_one (hz 1) (hz 3) (hz 4))
        (abs_mul3_one (hz 1) (hz 4) (hz 4))
    have hd3_5 : |p.eval3_5 z - (
        (toReal a.c0 * toReal b.c3_222 +
          toReal a.c1_2 * toReal b.c2_22 +
          toReal a.c2_22 * toReal b.c1_2 +
          toReal a.c3_222 * toReal b.c0) * (z 2 * z 2 * z 2) +
        (toReal a.c0 * toReal b.c3_223 +
          toReal a.c1_2 * toReal b.c2_23 +
          toReal a.c1_3 * toReal b.c2_22 +
          toReal a.c2_22 * toReal b.c1_3 +
          toReal a.c2_23 * toReal b.c1_2 +
          toReal a.c3_223 * toReal b.c0) * (z 2 * z 2 * z 3) +
        (toReal a.c0 * toReal b.c3_224 +
          toReal a.c1_2 * toReal b.c2_24 +
          toReal a.c1_4 * toReal b.c2_22 +
          toReal a.c2_22 * toReal b.c1_4 +
          toReal a.c2_24 * toReal b.c1_2 +
          toReal a.c3_224 * toReal b.c0) * (z 2 * z 2 * z 4) +
        (toReal a.c0 * toReal b.c3_233 +
          toReal a.c1_2 * toReal b.c2_33 +
          toReal a.c1_3 * toReal b.c2_23 +
          toReal a.c2_23 * toReal b.c1_3 +
          toReal a.c2_33 * toReal b.c1_2 +
          toReal a.c3_233 * toReal b.c0) * (z 2 * z 3 * z 3) +
        (toReal a.c0 * toReal b.c3_234 +
          toReal a.c1_2 * toReal b.c2_34 +
          toReal a.c1_3 * toReal b.c2_24 +
          toReal a.c1_4 * toReal b.c2_23 +
          toReal a.c2_23 * toReal b.c1_4 +
          toReal a.c2_24 * toReal b.c1_3 +
          toReal a.c2_34 * toReal b.c1_2 +
          toReal a.c3_234 * toReal b.c0) * (z 2 * z 3 * z 4))| ≤
        radReal 30 := by
      dsimp only [p, TM3_5.eval3_5]; exact chunk5_err_sum rfl
        (madd4_props ra0 b3_5_0 a1_2 b2_1_4 a2_1_4 b1_2 a3_5_0 rb0).2
        (madd6_props ra0 b3_5_1 a1_2 b2_2_0 a1_3 b2_1_4 a2_1_4 b1_3 a2_2_0 b1_2 a3_5_1 rb0).2
        (madd6_props ra0 b3_5_2 a1_2 b2_2_1 a1_4 b2_1_4 a2_1_4 b1_4 a2_2_1 b1_2 a3_5_2 rb0).2
        (madd6_props ra0 b3_5_3 a1_2 b2_2_2 a1_3 b2_2_0 a2_2_0 b1_3 a2_2_2 b1_2 a3_5_3 rb0).2
        (madd8_props ra0 b3_5_4 a1_2 b2_2_3 a1_3 b2_2_1 a1_4 b2_2_0
          a2_2_0 b1_4 a2_2_1 b1_3 a2_2_3 b1_2 a3_5_4 rb0).2
        (abs_mul3_one (hz 2) (hz 2) (hz 2)) (abs_mul3_one (hz 2) (hz 2) (hz 3))
        (abs_mul3_one (hz 2) (hz 2) (hz 4)) (abs_mul3_one (hz 2) (hz 3) (hz 3))
        (abs_mul3_one (hz 2) (hz 3) (hz 4))
    have hd3_6 : |p.eval3_6 z - (
        (toReal a.c0 * toReal b.c3_244 +
          toReal a.c1_2 * toReal b.c2_44 +
          toReal a.c1_4 * toReal b.c2_24 +
          toReal a.c2_24 * toReal b.c1_4 +
          toReal a.c2_44 * toReal b.c1_2 +
          toReal a.c3_244 * toReal b.c0) * (z 2 * z 4 * z 4) +
        (toReal a.c0 * toReal b.c3_333 +
          toReal a.c1_3 * toReal b.c2_33 +
          toReal a.c2_33 * toReal b.c1_3 +
          toReal a.c3_333 * toReal b.c0) * (z 3 * z 3 * z 3) +
        (toReal a.c0 * toReal b.c3_334 +
          toReal a.c1_3 * toReal b.c2_34 +
          toReal a.c1_4 * toReal b.c2_33 +
          toReal a.c2_33 * toReal b.c1_4 +
          toReal a.c2_34 * toReal b.c1_3 +
          toReal a.c3_334 * toReal b.c0) * (z 3 * z 3 * z 4) +
        (toReal a.c0 * toReal b.c3_344 +
          toReal a.c1_3 * toReal b.c2_44 +
          toReal a.c1_4 * toReal b.c2_34 +
          toReal a.c2_34 * toReal b.c1_4 +
          toReal a.c2_44 * toReal b.c1_3 +
          toReal a.c3_344 * toReal b.c0) * (z 3 * z 4 * z 4) +
        (toReal a.c0 * toReal b.c3_444 +
          toReal a.c1_4 * toReal b.c2_44 +
          toReal a.c2_44 * toReal b.c1_4 +
          toReal a.c3_444 * toReal b.c0) * (z 4 * z 4 * z 4))| ≤
        radReal 26 := by
      dsimp only [p, TM3_5.eval3_6]; exact chunk5_err_sum rfl
        (madd6_props ra0 b3_6_0 a1_2 b2_2_4 a1_4 b2_2_1 a2_2_1 b1_4 a2_2_4 b1_2 a3_6_0 rb0).2
        (madd4_props ra0 b3_6_1 a1_3 b2_2_2 a2_2_2 b1_3 a3_6_1 rb0).2
        (madd6_props ra0 b3_6_2 a1_3 b2_2_3 a1_4 b2_2_2 a2_2_2 b1_4 a2_2_3 b1_3 a3_6_2 rb0).2
        (madd6_props ra0 b3_6_3 a1_3 b2_2_4 a1_4 b2_2_3 a2_2_3 b1_4 a2_2_4 b1_3 a3_6_3 rb0).2
        (madd4_props ra0 b3_6_4 a1_4 b2_2_4 a2_2_4 b1_4 a3_6_4 rb0).2
        (abs_mul3_one (hz 2) (hz 4) (hz 4)) (abs_mul3_one (hz 3) (hz 3) (hz 3))
        (abs_mul3_one (hz 3) (hz 3) (hz 4)) (abs_mul3_one (hz 3) (hz 4) (hz 4))
        (abs_mul3_one (hz 4) (hz 4) (hz 4))
    have hd3 : |p.eval3 z - (a.eval0 * b.eval3 z + a.eval1 z * b.eval2 z +
        a.eval2 z * b.eval1 z + a.eval3 z * b.eval0)| ≤ radReal 220 := by
      rw [TM3_5.poly_mul_d3]
      have h220 : radReal 28 + radReal 36 + radReal 36 + radReal 28 +
          radReal 36 + radReal 30 + radReal 26 = radReal 220 := by
        simp only [← radReal_add]
      set t3_0 :=
        (toReal a.c0 * toReal b.c3_000 +
          toReal a.c1_0 * toReal b.c2_00 +
          toReal a.c2_00 * toReal b.c1_0 +
          toReal a.c3_000 * toReal b.c0) * (z 0 * z 0 * z 0) +
        (toReal a.c0 * toReal b.c3_001 +
          toReal a.c1_0 * toReal b.c2_01 +
          toReal a.c1_1 * toReal b.c2_00 +
          toReal a.c2_00 * toReal b.c1_1 +
          toReal a.c2_01 * toReal b.c1_0 +
          toReal a.c3_001 * toReal b.c0) * (z 0 * z 0 * z 1) +
        (toReal a.c0 * toReal b.c3_002 +
          toReal a.c1_0 * toReal b.c2_02 +
          toReal a.c1_2 * toReal b.c2_00 +
          toReal a.c2_00 * toReal b.c1_2 +
          toReal a.c2_02 * toReal b.c1_0 +
          toReal a.c3_002 * toReal b.c0) * (z 0 * z 0 * z 2) +
        (toReal a.c0 * toReal b.c3_003 +
          toReal a.c1_0 * toReal b.c2_03 +
          toReal a.c1_3 * toReal b.c2_00 +
          toReal a.c2_00 * toReal b.c1_3 +
          toReal a.c2_03 * toReal b.c1_0 +
          toReal a.c3_003 * toReal b.c0) * (z 0 * z 0 * z 3) +
        (toReal a.c0 * toReal b.c3_004 +
          toReal a.c1_0 * toReal b.c2_04 +
          toReal a.c1_4 * toReal b.c2_00 +
          toReal a.c2_00 * toReal b.c1_4 +
          toReal a.c2_04 * toReal b.c1_0 +
          toReal a.c3_004 * toReal b.c0) * (z 0 * z 0 * z 4)
      set t3_1 :=
        (toReal a.c0 * toReal b.c3_011 +
          toReal a.c1_0 * toReal b.c2_11 +
          toReal a.c1_1 * toReal b.c2_01 +
          toReal a.c2_01 * toReal b.c1_1 +
          toReal a.c2_11 * toReal b.c1_0 +
          toReal a.c3_011 * toReal b.c0) * (z 0 * z 1 * z 1) +
        (toReal a.c0 * toReal b.c3_012 +
          toReal a.c1_0 * toReal b.c2_12 +
          toReal a.c1_1 * toReal b.c2_02 +
          toReal a.c1_2 * toReal b.c2_01 +
          toReal a.c2_01 * toReal b.c1_2 +
          toReal a.c2_02 * toReal b.c1_1 +
          toReal a.c2_12 * toReal b.c1_0 +
          toReal a.c3_012 * toReal b.c0) * (z 0 * z 1 * z 2) +
        (toReal a.c0 * toReal b.c3_013 +
          toReal a.c1_0 * toReal b.c2_13 +
          toReal a.c1_1 * toReal b.c2_03 +
          toReal a.c1_3 * toReal b.c2_01 +
          toReal a.c2_01 * toReal b.c1_3 +
          toReal a.c2_03 * toReal b.c1_1 +
          toReal a.c2_13 * toReal b.c1_0 +
          toReal a.c3_013 * toReal b.c0) * (z 0 * z 1 * z 3) +
        (toReal a.c0 * toReal b.c3_014 +
          toReal a.c1_0 * toReal b.c2_14 +
          toReal a.c1_1 * toReal b.c2_04 +
          toReal a.c1_4 * toReal b.c2_01 +
          toReal a.c2_01 * toReal b.c1_4 +
          toReal a.c2_04 * toReal b.c1_1 +
          toReal a.c2_14 * toReal b.c1_0 +
          toReal a.c3_014 * toReal b.c0) * (z 0 * z 1 * z 4) +
        (toReal a.c0 * toReal b.c3_022 +
          toReal a.c1_0 * toReal b.c2_22 +
          toReal a.c1_2 * toReal b.c2_02 +
          toReal a.c2_02 * toReal b.c1_2 +
          toReal a.c2_22 * toReal b.c1_0 +
          toReal a.c3_022 * toReal b.c0) * (z 0 * z 2 * z 2)
      set t3_2 :=
        (toReal a.c0 * toReal b.c3_023 +
          toReal a.c1_0 * toReal b.c2_23 +
          toReal a.c1_2 * toReal b.c2_03 +
          toReal a.c1_3 * toReal b.c2_02 +
          toReal a.c2_02 * toReal b.c1_3 +
          toReal a.c2_03 * toReal b.c1_2 +
          toReal a.c2_23 * toReal b.c1_0 +
          toReal a.c3_023 * toReal b.c0) * (z 0 * z 2 * z 3) +
        (toReal a.c0 * toReal b.c3_024 +
          toReal a.c1_0 * toReal b.c2_24 +
          toReal a.c1_2 * toReal b.c2_04 +
          toReal a.c1_4 * toReal b.c2_02 +
          toReal a.c2_02 * toReal b.c1_4 +
          toReal a.c2_04 * toReal b.c1_2 +
          toReal a.c2_24 * toReal b.c1_0 +
          toReal a.c3_024 * toReal b.c0) * (z 0 * z 2 * z 4) +
        (toReal a.c0 * toReal b.c3_033 +
          toReal a.c1_0 * toReal b.c2_33 +
          toReal a.c1_3 * toReal b.c2_03 +
          toReal a.c2_03 * toReal b.c1_3 +
          toReal a.c2_33 * toReal b.c1_0 +
          toReal a.c3_033 * toReal b.c0) * (z 0 * z 3 * z 3) +
        (toReal a.c0 * toReal b.c3_034 +
          toReal a.c1_0 * toReal b.c2_34 +
          toReal a.c1_3 * toReal b.c2_04 +
          toReal a.c1_4 * toReal b.c2_03 +
          toReal a.c2_03 * toReal b.c1_4 +
          toReal a.c2_04 * toReal b.c1_3 +
          toReal a.c2_34 * toReal b.c1_0 +
          toReal a.c3_034 * toReal b.c0) * (z 0 * z 3 * z 4) +
        (toReal a.c0 * toReal b.c3_044 +
          toReal a.c1_0 * toReal b.c2_44 +
          toReal a.c1_4 * toReal b.c2_04 +
          toReal a.c2_04 * toReal b.c1_4 +
          toReal a.c2_44 * toReal b.c1_0 +
          toReal a.c3_044 * toReal b.c0) * (z 0 * z 4 * z 4)
      set t3_3 :=
        (toReal a.c0 * toReal b.c3_111 +
          toReal a.c1_1 * toReal b.c2_11 +
          toReal a.c2_11 * toReal b.c1_1 +
          toReal a.c3_111 * toReal b.c0) * (z 1 * z 1 * z 1) +
        (toReal a.c0 * toReal b.c3_112 +
          toReal a.c1_1 * toReal b.c2_12 +
          toReal a.c1_2 * toReal b.c2_11 +
          toReal a.c2_11 * toReal b.c1_2 +
          toReal a.c2_12 * toReal b.c1_1 +
          toReal a.c3_112 * toReal b.c0) * (z 1 * z 1 * z 2) +
        (toReal a.c0 * toReal b.c3_113 +
          toReal a.c1_1 * toReal b.c2_13 +
          toReal a.c1_3 * toReal b.c2_11 +
          toReal a.c2_11 * toReal b.c1_3 +
          toReal a.c2_13 * toReal b.c1_1 +
          toReal a.c3_113 * toReal b.c0) * (z 1 * z 1 * z 3) +
        (toReal a.c0 * toReal b.c3_114 +
          toReal a.c1_1 * toReal b.c2_14 +
          toReal a.c1_4 * toReal b.c2_11 +
          toReal a.c2_11 * toReal b.c1_4 +
          toReal a.c2_14 * toReal b.c1_1 +
          toReal a.c3_114 * toReal b.c0) * (z 1 * z 1 * z 4) +
        (toReal a.c0 * toReal b.c3_122 +
          toReal a.c1_1 * toReal b.c2_22 +
          toReal a.c1_2 * toReal b.c2_12 +
          toReal a.c2_12 * toReal b.c1_2 +
          toReal a.c2_22 * toReal b.c1_1 +
          toReal a.c3_122 * toReal b.c0) * (z 1 * z 2 * z 2)
      set t3_4 :=
        (toReal a.c0 * toReal b.c3_123 +
          toReal a.c1_1 * toReal b.c2_23 +
          toReal a.c1_2 * toReal b.c2_13 +
          toReal a.c1_3 * toReal b.c2_12 +
          toReal a.c2_12 * toReal b.c1_3 +
          toReal a.c2_13 * toReal b.c1_2 +
          toReal a.c2_23 * toReal b.c1_1 +
          toReal a.c3_123 * toReal b.c0) * (z 1 * z 2 * z 3) +
        (toReal a.c0 * toReal b.c3_124 +
          toReal a.c1_1 * toReal b.c2_24 +
          toReal a.c1_2 * toReal b.c2_14 +
          toReal a.c1_4 * toReal b.c2_12 +
          toReal a.c2_12 * toReal b.c1_4 +
          toReal a.c2_14 * toReal b.c1_2 +
          toReal a.c2_24 * toReal b.c1_1 +
          toReal a.c3_124 * toReal b.c0) * (z 1 * z 2 * z 4) +
        (toReal a.c0 * toReal b.c3_133 +
          toReal a.c1_1 * toReal b.c2_33 +
          toReal a.c1_3 * toReal b.c2_13 +
          toReal a.c2_13 * toReal b.c1_3 +
          toReal a.c2_33 * toReal b.c1_1 +
          toReal a.c3_133 * toReal b.c0) * (z 1 * z 3 * z 3) +
        (toReal a.c0 * toReal b.c3_134 +
          toReal a.c1_1 * toReal b.c2_34 +
          toReal a.c1_3 * toReal b.c2_14 +
          toReal a.c1_4 * toReal b.c2_13 +
          toReal a.c2_13 * toReal b.c1_4 +
          toReal a.c2_14 * toReal b.c1_3 +
          toReal a.c2_34 * toReal b.c1_1 +
          toReal a.c3_134 * toReal b.c0) * (z 1 * z 3 * z 4) +
        (toReal a.c0 * toReal b.c3_144 +
          toReal a.c1_1 * toReal b.c2_44 +
          toReal a.c1_4 * toReal b.c2_14 +
          toReal a.c2_14 * toReal b.c1_4 +
          toReal a.c2_44 * toReal b.c1_1 +
          toReal a.c3_144 * toReal b.c0) * (z 1 * z 4 * z 4)
      set t3_5 :=
        (toReal a.c0 * toReal b.c3_222 +
          toReal a.c1_2 * toReal b.c2_22 +
          toReal a.c2_22 * toReal b.c1_2 +
          toReal a.c3_222 * toReal b.c0) * (z 2 * z 2 * z 2) +
        (toReal a.c0 * toReal b.c3_223 +
          toReal a.c1_2 * toReal b.c2_23 +
          toReal a.c1_3 * toReal b.c2_22 +
          toReal a.c2_22 * toReal b.c1_3 +
          toReal a.c2_23 * toReal b.c1_2 +
          toReal a.c3_223 * toReal b.c0) * (z 2 * z 2 * z 3) +
        (toReal a.c0 * toReal b.c3_224 +
          toReal a.c1_2 * toReal b.c2_24 +
          toReal a.c1_4 * toReal b.c2_22 +
          toReal a.c2_22 * toReal b.c1_4 +
          toReal a.c2_24 * toReal b.c1_2 +
          toReal a.c3_224 * toReal b.c0) * (z 2 * z 2 * z 4) +
        (toReal a.c0 * toReal b.c3_233 +
          toReal a.c1_2 * toReal b.c2_33 +
          toReal a.c1_3 * toReal b.c2_23 +
          toReal a.c2_23 * toReal b.c1_3 +
          toReal a.c2_33 * toReal b.c1_2 +
          toReal a.c3_233 * toReal b.c0) * (z 2 * z 3 * z 3) +
        (toReal a.c0 * toReal b.c3_234 +
          toReal a.c1_2 * toReal b.c2_34 +
          toReal a.c1_3 * toReal b.c2_24 +
          toReal a.c1_4 * toReal b.c2_23 +
          toReal a.c2_23 * toReal b.c1_4 +
          toReal a.c2_24 * toReal b.c1_3 +
          toReal a.c2_34 * toReal b.c1_2 +
          toReal a.c3_234 * toReal b.c0) * (z 2 * z 3 * z 4)
      set t3_6 :=
        (toReal a.c0 * toReal b.c3_244 +
          toReal a.c1_2 * toReal b.c2_44 +
          toReal a.c1_4 * toReal b.c2_24 +
          toReal a.c2_24 * toReal b.c1_4 +
          toReal a.c2_44 * toReal b.c1_2 +
          toReal a.c3_244 * toReal b.c0) * (z 2 * z 4 * z 4) +
        (toReal a.c0 * toReal b.c3_333 +
          toReal a.c1_3 * toReal b.c2_33 +
          toReal a.c2_33 * toReal b.c1_3 +
          toReal a.c3_333 * toReal b.c0) * (z 3 * z 3 * z 3) +
        (toReal a.c0 * toReal b.c3_334 +
          toReal a.c1_3 * toReal b.c2_34 +
          toReal a.c1_4 * toReal b.c2_33 +
          toReal a.c2_33 * toReal b.c1_4 +
          toReal a.c2_34 * toReal b.c1_3 +
          toReal a.c3_334 * toReal b.c0) * (z 3 * z 3 * z 4) +
        (toReal a.c0 * toReal b.c3_344 +
          toReal a.c1_3 * toReal b.c2_44 +
          toReal a.c1_4 * toReal b.c2_34 +
          toReal a.c2_34 * toReal b.c1_4 +
          toReal a.c2_44 * toReal b.c1_3 +
          toReal a.c3_344 * toReal b.c0) * (z 3 * z 4 * z 4) +
        (toReal a.c0 * toReal b.c3_444 +
          toReal a.c1_4 * toReal b.c2_44 +
          toReal a.c2_44 * toReal b.c1_4 +
          toReal a.c3_444 * toReal b.c0) * (z 4 * z 4 * z 4)
      have hsp : p.eval3 z - (t3_0 + t3_1 + t3_2 + t3_3 + t3_4 + t3_5 + t3_6) =
          (p.eval3_0 z - t3_0) + (p.eval3_1 z - t3_1) + (p.eval3_2 z - t3_2) +
          (p.eval3_3 z - t3_3) + (p.eval3_4 z - t3_4) + (p.eval3_5 z - t3_5) +
          (p.eval3_6 z - t3_6) := by dsimp only [TM3_5.eval3]; ring
      rw [hsp]
      have hs7 := abs_sum7_le (p.eval3_0 z - t3_0) (p.eval3_1 z - t3_1) (p.eval3_2 z - t3_2)
        (p.eval3_3 z - t3_3) (p.eval3_4 z - t3_4) (p.eval3_5 z - t3_5) (p.eval3_6 z - t3_6)
      linarith only [hs7, hd3_0, hd3_1, hd3_2, hd3_3, hd3_4, hd3_5, hd3_6, h220]
    have ht1 : |a.eval1 z * b.eval3 z| ≤ radReal (rmulHi a.mag1 b.mag3) := by
      rw [abs_mul]; exact (mul_le_mul (a.eval1_abs_le hz) (b.eval3_abs_le hz)
        (abs_nonneg _) (radReal_nonneg _)).trans (le_rmulHi _ _)
    have ht2 : |a.eval3 z * b.eval1 z| ≤ radReal (rmulHi a.mag3 b.mag1) := by
      rw [abs_mul]; exact (mul_le_mul (a.eval3_abs_le hz) (b.eval1_abs_le hz)
        (abs_nonneg _) (radReal_nonneg _)).trans (le_rmulHi _ _)
    have ht3 : |a.eval2 z * b.eval2 z| ≤ radReal (rmulHi a.mag2 b.mag2) := by
      rw [abs_mul]; exact (mul_le_mul (a.eval2_abs_le hz) (b.eval2_abs_le hz)
        (abs_nonneg _) (radReal_nonneg _)).trans (le_rmulHi _ _)
    have ht4 : |a.eval2 z * b.eval3 z| ≤ radReal (rmulHi a.mag2 b.mag3) := by
      rw [abs_mul]; exact (mul_le_mul (a.eval2_abs_le hz) (b.eval3_abs_le hz)
        (abs_nonneg _) (radReal_nonneg _)).trans (le_rmulHi _ _)
    have ht5 : |a.eval3 z * b.eval2 z| ≤ radReal (rmulHi a.mag3 b.mag2) := by
      rw [abs_mul]; exact (mul_le_mul (a.eval3_abs_le hz) (b.eval2_abs_le hz)
        (abs_nonneg _) (radReal_nonneg _)).trans (le_rmulHi _ _)
    have ht6 : |a.eval3 z * b.eval3 z| ≤ radReal (rmulHi a.mag3 b.mag3) := by
      rw [abs_mul]; exact (mul_le_mul (a.eval3_abs_le hz) (b.eval3_abs_le hz)
        (abs_nonneg _) (radReal_nonneg _)).trans (le_rmulHi _ _)
    have hre1 : |a.evalPoly z * (g z - b.evalPoly z)| ≤
        radReal (rmulHi (a.mag0 + a.mag1 + a.mag2 + a.mag3) b.rad) := by
      rw [abs_mul]; exact (mul_le_mul (a.evalPoly_abs_le hz) (hrb z hz)
        (abs_nonneg _) (radReal_nonneg _)).trans (le_rmulHi _ _)
    have hre2 : |b.evalPoly z * (f z - a.evalPoly z)| ≤
        radReal (rmulHi (b.mag0 + b.mag1 + b.mag2 + b.mag3) a.rad) := by
      rw [abs_mul]; exact (mul_le_mul (b.evalPoly_abs_le hz) (hra z hz)
        (abs_nonneg _) (radReal_nonneg _)).trans (le_rmulHi _ _)
    have hre3 : |(f z - a.evalPoly z) * (g z - b.evalPoly z)| ≤ radReal (rmulHi a.rad b.rad) := by
      rw [abs_mul]; exact (mul_le_mul (hra z hz) (hrb z hz)
        (abs_nonneg _) (radReal_nonneg _)).trans (le_rmulHi _ _)
    have hmaster : f z * g z - p.evalPoly z =
        (-(p.eval0 - a.eval0 * b.eval0) -
         (p.eval1 z - (a.eval0 * b.eval1 z + a.eval1 z * b.eval0)) -
         (p.eval2 z - (a.eval0 * b.eval2 z + a.eval1 z * b.eval1 z + a.eval2 z * b.eval0)) -
         (p.eval3 z - (a.eval0 * b.eval3 z + a.eval1 z * b.eval2 z +
           a.eval2 z * b.eval1 z + a.eval3 z * b.eval0))) +
        ((a.eval1 z * b.eval3 z + a.eval3 z * b.eval1 z + a.eval2 z * b.eval2 z +
          a.eval2 z * b.eval3 z + a.eval3 z * b.eval2 z) + a.eval3 z * b.eval3 z) +
        (a.evalPoly z * (g z - b.evalPoly z) + b.evalPoly z * (f z - a.evalPoly z) +
          (f z - a.evalPoly z) * (g z - b.evalPoly z)) := by
      dsimp only [TM3_5.evalPoly]; ring
    change |f z * g z - p.evalPoly z| ≤ radReal (tail + rem + 286)
    rw [hmaster]; dsimp only [tail, rem]; simp only [radReal_add]
    have h286 : radReal 1 + radReal 10 + radReal 55 + radReal 220 = radReal 286 := by
      simp only [← radReal_add]
    have s_top := abs_add_le
      ((-(p.eval0 - a.eval0 * b.eval0) -
        (p.eval1 z - (a.eval0 * b.eval1 z + a.eval1 z * b.eval0)) -
        (p.eval2 z - (a.eval0 * b.eval2 z + a.eval1 z * b.eval1 z + a.eval2 z * b.eval0)) -
        (p.eval3 z - (a.eval0 * b.eval3 z + a.eval1 z * b.eval2 z +
          a.eval2 z * b.eval1 z + a.eval3 z * b.eval0))) +
       ((a.eval1 z * b.eval3 z + a.eval3 z * b.eval1 z + a.eval2 z * b.eval2 z +
         a.eval2 z * b.eval3 z + a.eval3 z * b.eval2 z) + a.eval3 z * b.eval3 z))
      (a.evalPoly z * (g z - b.evalPoly z) + b.evalPoly z * (f z - a.evalPoly z) +
        (f z - a.evalPoly z) * (g z - b.evalPoly z))
    have s_mid := abs_add_le
      (-(p.eval0 - a.eval0 * b.eval0) -
        (p.eval1 z - (a.eval0 * b.eval1 z + a.eval1 z * b.eval0)) -
        (p.eval2 z - (a.eval0 * b.eval2 z + a.eval1 z * b.eval1 z + a.eval2 z * b.eval0)) -
        (p.eval3 z - (a.eval0 * b.eval3 z + a.eval1 z * b.eval2 z +
          a.eval2 z * b.eval1 z + a.eval3 z * b.eval0)))
      ((a.eval1 z * b.eval3 z + a.eval3 z * b.eval1 z + a.eval2 z * b.eval2 z +
        a.eval2 z * b.eval3 z + a.eval3 z * b.eval2 z) + a.eval3 z * b.eval3 z)
    have s_p1 := abs_sub
      (-(p.eval0 - a.eval0 * b.eval0) -
        (p.eval1 z - (a.eval0 * b.eval1 z + a.eval1 z * b.eval0)) -
        (p.eval2 z - (a.eval0 * b.eval2 z + a.eval1 z * b.eval1 z + a.eval2 z * b.eval0)))
      (p.eval3 z - (a.eval0 * b.eval3 z + a.eval1 z * b.eval2 z +
        a.eval2 z * b.eval1 z + a.eval3 z * b.eval0))
    have s_p2 := abs_sub
      (-(p.eval0 - a.eval0 * b.eval0) -
        (p.eval1 z - (a.eval0 * b.eval1 z + a.eval1 z * b.eval0)))
      (p.eval2 z - (a.eval0 * b.eval2 z + a.eval1 z * b.eval1 z + a.eval2 z * b.eval0))
    have s_p3 := abs_sub (-(p.eval0 - a.eval0 * b.eval0))
      (p.eval1 z - (a.eval0 * b.eval1 z + a.eval1 z * b.eval0))
    rw [abs_neg] at s_p3
    have s_t0 := abs_add_le
      (a.eval1 z * b.eval3 z + a.eval3 z * b.eval1 z + a.eval2 z * b.eval2 z +
        a.eval2 z * b.eval3 z + a.eval3 z * b.eval2 z) (a.eval3 z * b.eval3 z)
    have s_t1 := abs_sum5_le (a.eval1 z * b.eval3 z) (a.eval3 z * b.eval1 z)
      (a.eval2 z * b.eval2 z) (a.eval2 z * b.eval3 z) (a.eval3 z * b.eval2 z)
    have s_r1 := abs_add_le
      (a.evalPoly z * (g z - b.evalPoly z) + b.evalPoly z * (f z - a.evalPoly z))
      ((f z - a.evalPoly z) * (g z - b.evalPoly z))
    have s_r2 := abs_add_le (a.evalPoly z * (g z - b.evalPoly z))
      (b.evalPoly z * (f z - a.evalPoly z))
    linarith only [s_top, s_mid, s_p1, s_p2, s_p3, s_t0, s_t1, s_r1, s_r2,
      hd0, hd1, hd2, hd3, ht1, ht2, ht3, ht4, ht5, ht6, hre1, hre2, hre3, h286]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    exact TM3_5.top_sound _

lemma TM3_5.sq_sound {a : TM3_5} {f : (Fin 5 → ℝ) → ℝ} (ha : a.Mem f) :
    a.sq.Mem (fun z => f z ^ 2) := by
  unfold TM3_5.sq
  by_cases h1 : a.ok = true
  · simp only [h1, ↓reduceIte]
    apply TM3_5.withCheck_mem
    intro _ _ z hz
    rcases ha h1 with ⟨ra, hra⟩
    rcases TM3_5.allInRange_split ra with ⟨ra0, ra1, ra2, ra3⟩
    rcases TM3_5.range1_unpack ra1 with ⟨a1_0, a1_1, a1_2, a1_3, a1_4⟩
    rcases TM3_5.range2_0_unpack ra2 with ⟨a2_0_0, a2_0_1, a2_0_2, a2_0_3, a2_0_4⟩
    rcases TM3_5.range2_1_unpack ra2 with ⟨a2_1_0, a2_1_1, a2_1_2, a2_1_3, a2_1_4⟩
    rcases TM3_5.range2_2_unpack ra2 with ⟨a2_2_0, a2_2_1, a2_2_2, a2_2_3, a2_2_4⟩
    rcases TM3_5.range3_0_unpack ra3 with ⟨a3_0_0, a3_0_1, a3_0_2, a3_0_3, a3_0_4⟩
    rcases TM3_5.range3_1_unpack ra3 with ⟨a3_1_0, a3_1_1, a3_1_2, a3_1_3, a3_1_4⟩
    rcases TM3_5.range3_2_unpack ra3 with ⟨a3_2_0, a3_2_1, a3_2_2, a3_2_3, a3_2_4⟩
    rcases TM3_5.range3_3_unpack ra3 with ⟨a3_3_0, a3_3_1, a3_3_2, a3_3_3, a3_3_4⟩
    rcases TM3_5.range3_4_unpack ra3 with ⟨a3_4_0, a3_4_1, a3_4_2, a3_4_3, a3_4_4⟩
    rcases TM3_5.range3_5_unpack ra3 with ⟨a3_5_0, a3_5_1, a3_5_2, a3_5_3, a3_5_4⟩
    rcases TM3_5.range3_6_unpack ra3 with ⟨a3_6_0, a3_6_1, a3_6_2, a3_6_3, a3_6_4⟩
    set tail := 2 * rmulHi a.mag1 a.mag3 + rmulHi a.mag2 a.mag2 +
      2 * rmulHi a.mag2 a.mag3 + rmulHi a.mag3 a.mag3
    set rem := 2 * rmulHi (a.mag0 + a.mag1 + a.mag2 + a.mag3) a.rad + rmulHi a.rad a.rad
    set p : TM3_5 := ⟨
      nmul a.c0 a.c0,
      smul2 a.c0 a.c1_0,
      smul2 a.c0 a.c1_1,
      smul2 a.c0 a.c1_2,
      smul2 a.c0 a.c1_3,
      smul2 a.c0 a.c1_4,
      nadd (smul2 a.c0 a.c2_00) (nmul a.c1_0 a.c1_0),
      nadd (smul2 a.c0 a.c2_01) (smul2 a.c1_0 a.c1_1),
      nadd (smul2 a.c0 a.c2_02) (smul2 a.c1_0 a.c1_2),
      nadd (smul2 a.c0 a.c2_03) (smul2 a.c1_0 a.c1_3),
      nadd (smul2 a.c0 a.c2_04) (smul2 a.c1_0 a.c1_4),
      nadd (smul2 a.c0 a.c2_11) (nmul a.c1_1 a.c1_1),
      nadd (smul2 a.c0 a.c2_12) (smul2 a.c1_1 a.c1_2),
      nadd (smul2 a.c0 a.c2_13) (smul2 a.c1_1 a.c1_3),
      nadd (smul2 a.c0 a.c2_14) (smul2 a.c1_1 a.c1_4),
      nadd (smul2 a.c0 a.c2_22) (nmul a.c1_2 a.c1_2),
      nadd (smul2 a.c0 a.c2_23) (smul2 a.c1_2 a.c1_3),
      nadd (smul2 a.c0 a.c2_24) (smul2 a.c1_2 a.c1_4),
      nadd (smul2 a.c0 a.c2_33) (nmul a.c1_3 a.c1_3),
      nadd (smul2 a.c0 a.c2_34) (smul2 a.c1_3 a.c1_4),
      nadd (smul2 a.c0 a.c2_44) (nmul a.c1_4 a.c1_4),
      nadd (smul2 a.c0 a.c3_000) (smul2 a.c1_0 a.c2_00),
      sq3_3 a.c0 a.c3_001 a.c1_0 a.c2_01 a.c2_00 a.c1_1,
      sq3_3 a.c0 a.c3_002 a.c1_0 a.c2_02 a.c2_00 a.c1_2,
      sq3_3 a.c0 a.c3_003 a.c1_0 a.c2_03 a.c2_00 a.c1_3,
      sq3_3 a.c0 a.c3_004 a.c1_0 a.c2_04 a.c2_00 a.c1_4,
      sq3_3 a.c0 a.c3_011 a.c1_0 a.c2_11 a.c2_01 a.c1_1,
      sq3_4 a.c0 a.c3_012 a.c1_0 a.c2_12 a.c2_02 a.c1_1 a.c2_01 a.c1_2,
      sq3_4 a.c0 a.c3_013 a.c1_0 a.c2_13 a.c2_03 a.c1_1 a.c2_01 a.c1_3,
      sq3_4 a.c0 a.c3_014 a.c1_0 a.c2_14 a.c2_04 a.c1_1 a.c2_01 a.c1_4,
      sq3_3 a.c0 a.c3_022 a.c1_0 a.c2_22 a.c2_02 a.c1_2,
      sq3_4 a.c0 a.c3_023 a.c1_0 a.c2_23 a.c2_03 a.c1_2 a.c2_02 a.c1_3,
      sq3_4 a.c0 a.c3_024 a.c1_0 a.c2_24 a.c2_04 a.c1_2 a.c2_02 a.c1_4,
      sq3_3 a.c0 a.c3_033 a.c1_0 a.c2_33 a.c2_03 a.c1_3,
      sq3_4 a.c0 a.c3_034 a.c1_0 a.c2_34 a.c2_04 a.c1_3 a.c2_03 a.c1_4,
      sq3_3 a.c0 a.c3_044 a.c1_0 a.c2_44 a.c2_04 a.c1_4,
      nadd (smul2 a.c0 a.c3_111) (smul2 a.c1_1 a.c2_11),
      sq3_3 a.c0 a.c3_112 a.c1_1 a.c2_12 a.c2_11 a.c1_2,
      sq3_3 a.c0 a.c3_113 a.c1_1 a.c2_13 a.c2_11 a.c1_3,
      sq3_3 a.c0 a.c3_114 a.c1_1 a.c2_14 a.c2_11 a.c1_4,
      sq3_3 a.c0 a.c3_122 a.c1_1 a.c2_22 a.c2_12 a.c1_2,
      sq3_4 a.c0 a.c3_123 a.c1_1 a.c2_23 a.c2_13 a.c1_2 a.c2_12 a.c1_3,
      sq3_4 a.c0 a.c3_124 a.c1_1 a.c2_24 a.c2_14 a.c1_2 a.c2_12 a.c1_4,
      sq3_3 a.c0 a.c3_133 a.c1_1 a.c2_33 a.c2_13 a.c1_3,
      sq3_4 a.c0 a.c3_134 a.c1_1 a.c2_34 a.c2_14 a.c1_3 a.c2_13 a.c1_4,
      sq3_3 a.c0 a.c3_144 a.c1_1 a.c2_44 a.c2_14 a.c1_4,
      nadd (smul2 a.c0 a.c3_222) (smul2 a.c1_2 a.c2_22),
      sq3_3 a.c0 a.c3_223 a.c1_2 a.c2_23 a.c2_22 a.c1_3,
      sq3_3 a.c0 a.c3_224 a.c1_2 a.c2_24 a.c2_22 a.c1_4,
      sq3_3 a.c0 a.c3_233 a.c1_2 a.c2_33 a.c2_23 a.c1_3,
      sq3_4 a.c0 a.c3_234 a.c1_2 a.c2_34 a.c2_24 a.c1_3 a.c2_23 a.c1_4,
      sq3_3 a.c0 a.c3_244 a.c1_2 a.c2_44 a.c2_24 a.c1_4,
      nadd (smul2 a.c0 a.c3_333) (smul2 a.c1_3 a.c2_33),
      sq3_3 a.c0 a.c3_334 a.c1_3 a.c2_34 a.c2_33 a.c1_4,
      sq3_3 a.c0 a.c3_344 a.c1_3 a.c2_44 a.c2_34 a.c1_4,
      nadd (smul2 a.c0 a.c3_444) (smul2 a.c1_4 a.c2_44),
      tail + rem + 286, true⟩
    have hd0 : |p.eval0 - a.eval0 * a.eval0| ≤ radReal 1 := (nmul_props ra0 ra0).2
    have hd1 : |p.eval1 z - 2 * (a.eval0 * a.eval1 z)| ≤ radReal 10 := by
      have hid : 2 * (a.eval0 * a.eval1 z) =
          (2 * (toReal a.c0 * toReal a.c1_0)) * z 0 +
          (2 * (toReal a.c0 * toReal a.c1_1)) * z 1 +
          (2 * (toReal a.c0 * toReal a.c1_2)) * z 2 +
          (2 * (toReal a.c0 * toReal a.c1_3)) * z 3 +
          (2 * (toReal a.c0 * toReal a.c1_4)) * z 4 := by
        dsimp only [TM3_5.eval0, TM3_5.eval1]; ring
      rw [hid]; dsimp only [p, TM3_5.eval1]; exact chunk5_err_sum rfl
        (smul2_props ra0 a1_0).2
        (smul2_props ra0 a1_1).2
        (smul2_props ra0 a1_2).2
        (smul2_props ra0 a1_3).2
        (smul2_props ra0 a1_4).2
        (hz 0) (hz 1) (hz 2) (hz 3) (hz 4)
    have hd2_0 : |p.eval2_0 z - (
        (2 * (toReal a.c0 * toReal a.c2_00) +
          toReal a.c1_0 * toReal a.c1_0) * (z 0 * z 0) +
        (2 * (toReal a.c0 * toReal a.c2_01) +
          2 * (toReal a.c1_0 * toReal a.c1_1)) * (z 0 * z 1) +
        (2 * (toReal a.c0 * toReal a.c2_02) +
          2 * (toReal a.c1_0 * toReal a.c1_2)) * (z 0 * z 2) +
        (2 * (toReal a.c0 * toReal a.c2_03) +
          2 * (toReal a.c1_0 * toReal a.c1_3)) * (z 0 * z 3) +
        (2 * (toReal a.c0 * toReal a.c2_04) +
          2 * (toReal a.c1_0 * toReal a.c1_4)) * (z 0 * z 4))| ≤
        radReal 19 := by
      dsimp only [p, TM3_5.eval2_0]; exact chunk5_err_sum rfl
        (sq_diag_props ra0 a2_0_0 a1_0)
        (sq_off_props ra0 a2_0_1 a1_0 a1_1)
        (sq_off_props ra0 a2_0_2 a1_0 a1_2)
        (sq_off_props ra0 a2_0_3 a1_0 a1_3)
        (sq_off_props ra0 a2_0_4 a1_0 a1_4)
        (abs_mul2_one (hz 0) (hz 0)) (abs_mul2_one (hz 0) (hz 1))
        (abs_mul2_one (hz 0) (hz 2)) (abs_mul2_one (hz 0) (hz 3)) (abs_mul2_one (hz 0) (hz 4))
    have hd2_1 : |p.eval2_1 z - (
        (2 * (toReal a.c0 * toReal a.c2_11) +
          toReal a.c1_1 * toReal a.c1_1) * (z 1 * z 1) +
        (2 * (toReal a.c0 * toReal a.c2_12) +
          2 * (toReal a.c1_1 * toReal a.c1_2)) * (z 1 * z 2) +
        (2 * (toReal a.c0 * toReal a.c2_13) +
          2 * (toReal a.c1_1 * toReal a.c1_3)) * (z 1 * z 3) +
        (2 * (toReal a.c0 * toReal a.c2_14) +
          2 * (toReal a.c1_1 * toReal a.c1_4)) * (z 1 * z 4) +
        (2 * (toReal a.c0 * toReal a.c2_22) +
          toReal a.c1_2 * toReal a.c1_2) * (z 2 * z 2))| ≤
        radReal 18 := by
      dsimp only [p, TM3_5.eval2_1]; exact chunk5_err_sum rfl
        (sq_diag_props ra0 a2_1_0 a1_1)
        (sq_off_props ra0 a2_1_1 a1_1 a1_2)
        (sq_off_props ra0 a2_1_2 a1_1 a1_3)
        (sq_off_props ra0 a2_1_3 a1_1 a1_4)
        (sq_diag_props ra0 a2_1_4 a1_2)
        (abs_mul2_one (hz 1) (hz 1)) (abs_mul2_one (hz 1) (hz 2))
        (abs_mul2_one (hz 1) (hz 3)) (abs_mul2_one (hz 1) (hz 4)) (abs_mul2_one (hz 2) (hz 2))
    have hd2_2 : |p.eval2_2 z - (
        (2 * (toReal a.c0 * toReal a.c2_23) +
          2 * (toReal a.c1_2 * toReal a.c1_3)) * (z 2 * z 3) +
        (2 * (toReal a.c0 * toReal a.c2_24) +
          2 * (toReal a.c1_2 * toReal a.c1_4)) * (z 2 * z 4) +
        (2 * (toReal a.c0 * toReal a.c2_33) +
          toReal a.c1_3 * toReal a.c1_3) * (z 3 * z 3) +
        (2 * (toReal a.c0 * toReal a.c2_34) +
          2 * (toReal a.c1_3 * toReal a.c1_4)) * (z 3 * z 4) +
        (2 * (toReal a.c0 * toReal a.c2_44) +
          toReal a.c1_4 * toReal a.c1_4) * (z 4 * z 4))| ≤
        radReal 18 := by
      dsimp only [p, TM3_5.eval2_2]; exact chunk5_err_sum rfl
        (sq_off_props ra0 a2_2_0 a1_2 a1_3)
        (sq_off_props ra0 a2_2_1 a1_2 a1_4)
        (sq_diag_props ra0 a2_2_2 a1_3)
        (sq_off_props ra0 a2_2_3 a1_3 a1_4)
        (sq_diag_props ra0 a2_2_4 a1_4)
        (abs_mul2_one (hz 2) (hz 3)) (abs_mul2_one (hz 2) (hz 4))
        (abs_mul2_one (hz 3) (hz 3)) (abs_mul2_one (hz 3) (hz 4)) (abs_mul2_one (hz 4) (hz 4))
    have hd2 : |p.eval2 z - (2 * (a.eval0 * a.eval2 z) + a.eval1 z * a.eval1 z)| ≤
        radReal 55 := by
      rw [TM3_5.poly_sq_d2]
      have h55 : radReal 19 + radReal 18 + radReal 18 = radReal 55 := by
        simp only [← radReal_add]
      set t2_0 :=
        (2 * (toReal a.c0 * toReal a.c2_00) +
          toReal a.c1_0 * toReal a.c1_0) * (z 0 * z 0) +
        (2 * (toReal a.c0 * toReal a.c2_01) +
          2 * (toReal a.c1_0 * toReal a.c1_1)) * (z 0 * z 1) +
        (2 * (toReal a.c0 * toReal a.c2_02) +
          2 * (toReal a.c1_0 * toReal a.c1_2)) * (z 0 * z 2) +
        (2 * (toReal a.c0 * toReal a.c2_03) +
          2 * (toReal a.c1_0 * toReal a.c1_3)) * (z 0 * z 3) +
        (2 * (toReal a.c0 * toReal a.c2_04) +
          2 * (toReal a.c1_0 * toReal a.c1_4)) * (z 0 * z 4)
      set t2_1 :=
        (2 * (toReal a.c0 * toReal a.c2_11) +
          toReal a.c1_1 * toReal a.c1_1) * (z 1 * z 1) +
        (2 * (toReal a.c0 * toReal a.c2_12) +
          2 * (toReal a.c1_1 * toReal a.c1_2)) * (z 1 * z 2) +
        (2 * (toReal a.c0 * toReal a.c2_13) +
          2 * (toReal a.c1_1 * toReal a.c1_3)) * (z 1 * z 3) +
        (2 * (toReal a.c0 * toReal a.c2_14) +
          2 * (toReal a.c1_1 * toReal a.c1_4)) * (z 1 * z 4) +
        (2 * (toReal a.c0 * toReal a.c2_22) +
          toReal a.c1_2 * toReal a.c1_2) * (z 2 * z 2)
      set t2_2 :=
        (2 * (toReal a.c0 * toReal a.c2_23) +
          2 * (toReal a.c1_2 * toReal a.c1_3)) * (z 2 * z 3) +
        (2 * (toReal a.c0 * toReal a.c2_24) +
          2 * (toReal a.c1_2 * toReal a.c1_4)) * (z 2 * z 4) +
        (2 * (toReal a.c0 * toReal a.c2_33) +
          toReal a.c1_3 * toReal a.c1_3) * (z 3 * z 3) +
        (2 * (toReal a.c0 * toReal a.c2_34) +
          2 * (toReal a.c1_3 * toReal a.c1_4)) * (z 3 * z 4) +
        (2 * (toReal a.c0 * toReal a.c2_44) +
          toReal a.c1_4 * toReal a.c1_4) * (z 4 * z 4)
      have hsp : p.eval2 z - (t2_0 + t2_1 + t2_2) =
          (p.eval2_0 z - t2_0) + (p.eval2_1 z - t2_1) + (p.eval2_2 z - t2_2) := by
        dsimp only [TM3_5.eval2]; ring
      rw [hsp]
      have s1 := abs_add_le ((p.eval2_0 z - t2_0) + (p.eval2_1 z - t2_1)) (p.eval2_2 z - t2_2)
      have s2 := abs_add_le (p.eval2_0 z - t2_0) (p.eval2_1 z - t2_1)
      linarith only [s1, s2, hd2_0, hd2_1, hd2_2, h55]
    have hd3_0 : |p.eval3_0 z - (
        (2 * (toReal a.c0 * toReal a.c3_000) +
          2 * (toReal a.c1_0 * toReal a.c2_00)) * (z 0 * z 0 * z 0) +
        (2 * (toReal a.c0 * toReal a.c3_001) +
          2 * (toReal a.c1_0 * toReal a.c2_01) +
          2 * (toReal a.c2_00 * toReal a.c1_1)) * (z 0 * z 0 * z 1) +
        (2 * (toReal a.c0 * toReal a.c3_002) +
          2 * (toReal a.c1_0 * toReal a.c2_02) +
          2 * (toReal a.c2_00 * toReal a.c1_2)) * (z 0 * z 0 * z 2) +
        (2 * (toReal a.c0 * toReal a.c3_003) +
          2 * (toReal a.c1_0 * toReal a.c2_03) +
          2 * (toReal a.c2_00 * toReal a.c1_3)) * (z 0 * z 0 * z 3) +
        (2 * (toReal a.c0 * toReal a.c3_004) +
          2 * (toReal a.c1_0 * toReal a.c2_04) +
          2 * (toReal a.c2_00 * toReal a.c1_4)) * (z 0 * z 0 * z 4))| ≤
        radReal 28 := by
      dsimp only [p, TM3_5.eval3_0]; exact chunk5_err_sum rfl
        (sq_off_props ra0 a3_0_0 a1_0 a2_0_0)
        (sq3_3_props ra0 a3_0_1 a1_0 a2_0_1 a2_0_0 a1_1)
        (sq3_3_props ra0 a3_0_2 a1_0 a2_0_2 a2_0_0 a1_2)
        (sq3_3_props ra0 a3_0_3 a1_0 a2_0_3 a2_0_0 a1_3)
        (sq3_3_props ra0 a3_0_4 a1_0 a2_0_4 a2_0_0 a1_4)
        (abs_mul3_one (hz 0) (hz 0) (hz 0)) (abs_mul3_one (hz 0) (hz 0) (hz 1))
        (abs_mul3_one (hz 0) (hz 0) (hz 2)) (abs_mul3_one (hz 0) (hz 0) (hz 3))
        (abs_mul3_one (hz 0) (hz 0) (hz 4))
    have hd3_1 : |p.eval3_1 z - (
        (2 * (toReal a.c0 * toReal a.c3_011) +
          2 * (toReal a.c1_0 * toReal a.c2_11) +
          2 * (toReal a.c2_01 * toReal a.c1_1)) * (z 0 * z 1 * z 1) +
        (2 * (toReal a.c0 * toReal a.c3_012) +
          2 * (toReal a.c1_0 * toReal a.c2_12) +
          2 * (toReal a.c2_02 * toReal a.c1_1) +
          2 * (toReal a.c2_01 * toReal a.c1_2)) * (z 0 * z 1 * z 2) +
        (2 * (toReal a.c0 * toReal a.c3_013) +
          2 * (toReal a.c1_0 * toReal a.c2_13) +
          2 * (toReal a.c2_03 * toReal a.c1_1) +
          2 * (toReal a.c2_01 * toReal a.c1_3)) * (z 0 * z 1 * z 3) +
        (2 * (toReal a.c0 * toReal a.c3_014) +
          2 * (toReal a.c1_0 * toReal a.c2_14) +
          2 * (toReal a.c2_04 * toReal a.c1_1) +
          2 * (toReal a.c2_01 * toReal a.c1_4)) * (z 0 * z 1 * z 4) +
        (2 * (toReal a.c0 * toReal a.c3_022) +
          2 * (toReal a.c1_0 * toReal a.c2_22) +
          2 * (toReal a.c2_02 * toReal a.c1_2)) * (z 0 * z 2 * z 2))| ≤
        radReal 36 := by
      dsimp only [p, TM3_5.eval3_1]; exact chunk5_err_sum rfl
        (sq3_3_props ra0 a3_1_0 a1_0 a2_1_0 a2_0_1 a1_1)
        (sq3_4_props ra0 a3_1_1 a1_0 a2_1_1 a2_0_2 a1_1 a2_0_1 a1_2)
        (sq3_4_props ra0 a3_1_2 a1_0 a2_1_2 a2_0_3 a1_1 a2_0_1 a1_3)
        (sq3_4_props ra0 a3_1_3 a1_0 a2_1_3 a2_0_4 a1_1 a2_0_1 a1_4)
        (sq3_3_props ra0 a3_1_4 a1_0 a2_1_4 a2_0_2 a1_2)
        (abs_mul3_one (hz 0) (hz 1) (hz 1)) (abs_mul3_one (hz 0) (hz 1) (hz 2))
        (abs_mul3_one (hz 0) (hz 1) (hz 3)) (abs_mul3_one (hz 0) (hz 1) (hz 4))
        (abs_mul3_one (hz 0) (hz 2) (hz 2))
    have hd3_2 : |p.eval3_2 z - (
        (2 * (toReal a.c0 * toReal a.c3_023) +
          2 * (toReal a.c1_0 * toReal a.c2_23) +
          2 * (toReal a.c2_03 * toReal a.c1_2) +
          2 * (toReal a.c2_02 * toReal a.c1_3)) * (z 0 * z 2 * z 3) +
        (2 * (toReal a.c0 * toReal a.c3_024) +
          2 * (toReal a.c1_0 * toReal a.c2_24) +
          2 * (toReal a.c2_04 * toReal a.c1_2) +
          2 * (toReal a.c2_02 * toReal a.c1_4)) * (z 0 * z 2 * z 4) +
        (2 * (toReal a.c0 * toReal a.c3_033) +
          2 * (toReal a.c1_0 * toReal a.c2_33) +
          2 * (toReal a.c2_03 * toReal a.c1_3)) * (z 0 * z 3 * z 3) +
        (2 * (toReal a.c0 * toReal a.c3_034) +
          2 * (toReal a.c1_0 * toReal a.c2_34) +
          2 * (toReal a.c2_04 * toReal a.c1_3) +
          2 * (toReal a.c2_03 * toReal a.c1_4)) * (z 0 * z 3 * z 4) +
        (2 * (toReal a.c0 * toReal a.c3_044) +
          2 * (toReal a.c1_0 * toReal a.c2_44) +
          2 * (toReal a.c2_04 * toReal a.c1_4)) * (z 0 * z 4 * z 4))| ≤
        radReal 36 := by
      dsimp only [p, TM3_5.eval3_2]; exact chunk5_err_sum rfl
        (sq3_4_props ra0 a3_2_0 a1_0 a2_2_0 a2_0_3 a1_2 a2_0_2 a1_3)
        (sq3_4_props ra0 a3_2_1 a1_0 a2_2_1 a2_0_4 a1_2 a2_0_2 a1_4)
        (sq3_3_props ra0 a3_2_2 a1_0 a2_2_2 a2_0_3 a1_3)
        (sq3_4_props ra0 a3_2_3 a1_0 a2_2_3 a2_0_4 a1_3 a2_0_3 a1_4)
        (sq3_3_props ra0 a3_2_4 a1_0 a2_2_4 a2_0_4 a1_4)
        (abs_mul3_one (hz 0) (hz 2) (hz 3)) (abs_mul3_one (hz 0) (hz 2) (hz 4))
        (abs_mul3_one (hz 0) (hz 3) (hz 3)) (abs_mul3_one (hz 0) (hz 3) (hz 4))
        (abs_mul3_one (hz 0) (hz 4) (hz 4))
    have hd3_3 : |p.eval3_3 z - (
        (2 * (toReal a.c0 * toReal a.c3_111) +
          2 * (toReal a.c1_1 * toReal a.c2_11)) * (z 1 * z 1 * z 1) +
        (2 * (toReal a.c0 * toReal a.c3_112) +
          2 * (toReal a.c1_1 * toReal a.c2_12) +
          2 * (toReal a.c2_11 * toReal a.c1_2)) * (z 1 * z 1 * z 2) +
        (2 * (toReal a.c0 * toReal a.c3_113) +
          2 * (toReal a.c1_1 * toReal a.c2_13) +
          2 * (toReal a.c2_11 * toReal a.c1_3)) * (z 1 * z 1 * z 3) +
        (2 * (toReal a.c0 * toReal a.c3_114) +
          2 * (toReal a.c1_1 * toReal a.c2_14) +
          2 * (toReal a.c2_11 * toReal a.c1_4)) * (z 1 * z 1 * z 4) +
        (2 * (toReal a.c0 * toReal a.c3_122) +
          2 * (toReal a.c1_1 * toReal a.c2_22) +
          2 * (toReal a.c2_12 * toReal a.c1_2)) * (z 1 * z 2 * z 2))| ≤
        radReal 28 := by
      dsimp only [p, TM3_5.eval3_3]; exact chunk5_err_sum rfl
        (sq_off_props ra0 a3_3_0 a1_1 a2_1_0)
        (sq3_3_props ra0 a3_3_1 a1_1 a2_1_1 a2_1_0 a1_2)
        (sq3_3_props ra0 a3_3_2 a1_1 a2_1_2 a2_1_0 a1_3)
        (sq3_3_props ra0 a3_3_3 a1_1 a2_1_3 a2_1_0 a1_4)
        (sq3_3_props ra0 a3_3_4 a1_1 a2_1_4 a2_1_1 a1_2)
        (abs_mul3_one (hz 1) (hz 1) (hz 1)) (abs_mul3_one (hz 1) (hz 1) (hz 2))
        (abs_mul3_one (hz 1) (hz 1) (hz 3)) (abs_mul3_one (hz 1) (hz 1) (hz 4))
        (abs_mul3_one (hz 1) (hz 2) (hz 2))
    have hd3_4 : |p.eval3_4 z - (
        (2 * (toReal a.c0 * toReal a.c3_123) +
          2 * (toReal a.c1_1 * toReal a.c2_23) +
          2 * (toReal a.c2_13 * toReal a.c1_2) +
          2 * (toReal a.c2_12 * toReal a.c1_3)) * (z 1 * z 2 * z 3) +
        (2 * (toReal a.c0 * toReal a.c3_124) +
          2 * (toReal a.c1_1 * toReal a.c2_24) +
          2 * (toReal a.c2_14 * toReal a.c1_2) +
          2 * (toReal a.c2_12 * toReal a.c1_4)) * (z 1 * z 2 * z 4) +
        (2 * (toReal a.c0 * toReal a.c3_133) +
          2 * (toReal a.c1_1 * toReal a.c2_33) +
          2 * (toReal a.c2_13 * toReal a.c1_3)) * (z 1 * z 3 * z 3) +
        (2 * (toReal a.c0 * toReal a.c3_134) +
          2 * (toReal a.c1_1 * toReal a.c2_34) +
          2 * (toReal a.c2_14 * toReal a.c1_3) +
          2 * (toReal a.c2_13 * toReal a.c1_4)) * (z 1 * z 3 * z 4) +
        (2 * (toReal a.c0 * toReal a.c3_144) +
          2 * (toReal a.c1_1 * toReal a.c2_44) +
          2 * (toReal a.c2_14 * toReal a.c1_4)) * (z 1 * z 4 * z 4))| ≤
        radReal 36 := by
      dsimp only [p, TM3_5.eval3_4]; exact chunk5_err_sum rfl
        (sq3_4_props ra0 a3_4_0 a1_1 a2_2_0 a2_1_2 a1_2 a2_1_1 a1_3)
        (sq3_4_props ra0 a3_4_1 a1_1 a2_2_1 a2_1_3 a1_2 a2_1_1 a1_4)
        (sq3_3_props ra0 a3_4_2 a1_1 a2_2_2 a2_1_2 a1_3)
        (sq3_4_props ra0 a3_4_3 a1_1 a2_2_3 a2_1_3 a1_3 a2_1_2 a1_4)
        (sq3_3_props ra0 a3_4_4 a1_1 a2_2_4 a2_1_3 a1_4)
        (abs_mul3_one (hz 1) (hz 2) (hz 3)) (abs_mul3_one (hz 1) (hz 2) (hz 4))
        (abs_mul3_one (hz 1) (hz 3) (hz 3)) (abs_mul3_one (hz 1) (hz 3) (hz 4))
        (abs_mul3_one (hz 1) (hz 4) (hz 4))
    have hd3_5 : |p.eval3_5 z - (
        (2 * (toReal a.c0 * toReal a.c3_222) +
          2 * (toReal a.c1_2 * toReal a.c2_22)) * (z 2 * z 2 * z 2) +
        (2 * (toReal a.c0 * toReal a.c3_223) +
          2 * (toReal a.c1_2 * toReal a.c2_23) +
          2 * (toReal a.c2_22 * toReal a.c1_3)) * (z 2 * z 2 * z 3) +
        (2 * (toReal a.c0 * toReal a.c3_224) +
          2 * (toReal a.c1_2 * toReal a.c2_24) +
          2 * (toReal a.c2_22 * toReal a.c1_4)) * (z 2 * z 2 * z 4) +
        (2 * (toReal a.c0 * toReal a.c3_233) +
          2 * (toReal a.c1_2 * toReal a.c2_33) +
          2 * (toReal a.c2_23 * toReal a.c1_3)) * (z 2 * z 3 * z 3) +
        (2 * (toReal a.c0 * toReal a.c3_234) +
          2 * (toReal a.c1_2 * toReal a.c2_34) +
          2 * (toReal a.c2_24 * toReal a.c1_3) +
          2 * (toReal a.c2_23 * toReal a.c1_4)) * (z 2 * z 3 * z 4))| ≤
        radReal 30 := by
      dsimp only [p, TM3_5.eval3_5]; exact chunk5_err_sum rfl
        (sq_off_props ra0 a3_5_0 a1_2 a2_1_4)
        (sq3_3_props ra0 a3_5_1 a1_2 a2_2_0 a2_1_4 a1_3)
        (sq3_3_props ra0 a3_5_2 a1_2 a2_2_1 a2_1_4 a1_4)
        (sq3_3_props ra0 a3_5_3 a1_2 a2_2_2 a2_2_0 a1_3)
        (sq3_4_props ra0 a3_5_4 a1_2 a2_2_3 a2_2_1 a1_3 a2_2_0 a1_4)
        (abs_mul3_one (hz 2) (hz 2) (hz 2)) (abs_mul3_one (hz 2) (hz 2) (hz 3))
        (abs_mul3_one (hz 2) (hz 2) (hz 4)) (abs_mul3_one (hz 2) (hz 3) (hz 3))
        (abs_mul3_one (hz 2) (hz 3) (hz 4))
    have hd3_6 : |p.eval3_6 z - (
        (2 * (toReal a.c0 * toReal a.c3_244) +
          2 * (toReal a.c1_2 * toReal a.c2_44) +
          2 * (toReal a.c2_24 * toReal a.c1_4)) * (z 2 * z 4 * z 4) +
        (2 * (toReal a.c0 * toReal a.c3_333) +
          2 * (toReal a.c1_3 * toReal a.c2_33)) * (z 3 * z 3 * z 3) +
        (2 * (toReal a.c0 * toReal a.c3_334) +
          2 * (toReal a.c1_3 * toReal a.c2_34) +
          2 * (toReal a.c2_33 * toReal a.c1_4)) * (z 3 * z 3 * z 4) +
        (2 * (toReal a.c0 * toReal a.c3_344) +
          2 * (toReal a.c1_3 * toReal a.c2_44) +
          2 * (toReal a.c2_34 * toReal a.c1_4)) * (z 3 * z 4 * z 4) +
        (2 * (toReal a.c0 * toReal a.c3_444) +
          2 * (toReal a.c1_4 * toReal a.c2_44)) * (z 4 * z 4 * z 4))| ≤
        radReal 26 := by
      dsimp only [p, TM3_5.eval3_6]; exact chunk5_err_sum rfl
        (sq3_3_props ra0 a3_6_0 a1_2 a2_2_4 a2_2_1 a1_4)
        (sq_off_props ra0 a3_6_1 a1_3 a2_2_2)
        (sq3_3_props ra0 a3_6_2 a1_3 a2_2_3 a2_2_2 a1_4)
        (sq3_3_props ra0 a3_6_3 a1_3 a2_2_4 a2_2_3 a1_4)
        (sq_off_props ra0 a3_6_4 a1_4 a2_2_4)
        (abs_mul3_one (hz 2) (hz 4) (hz 4)) (abs_mul3_one (hz 3) (hz 3) (hz 3))
        (abs_mul3_one (hz 3) (hz 3) (hz 4)) (abs_mul3_one (hz 3) (hz 4) (hz 4))
        (abs_mul3_one (hz 4) (hz 4) (hz 4))
    have hd3 : |p.eval3 z - (2 * (a.eval0 * a.eval3 z) + 2 * (a.eval1 z * a.eval2 z))| ≤
        radReal 220 := by
      rw [TM3_5.poly_sq_d3]
      have h220 : radReal 28 + radReal 36 + radReal 36 + radReal 28 +
          radReal 36 + radReal 30 + radReal 26 = radReal 220 := by
        simp only [← radReal_add]
      set t3_0 :=
        (2 * (toReal a.c0 * toReal a.c3_000) +
          2 * (toReal a.c1_0 * toReal a.c2_00)) * (z 0 * z 0 * z 0) +
        (2 * (toReal a.c0 * toReal a.c3_001) +
          2 * (toReal a.c1_0 * toReal a.c2_01) +
          2 * (toReal a.c2_00 * toReal a.c1_1)) * (z 0 * z 0 * z 1) +
        (2 * (toReal a.c0 * toReal a.c3_002) +
          2 * (toReal a.c1_0 * toReal a.c2_02) +
          2 * (toReal a.c2_00 * toReal a.c1_2)) * (z 0 * z 0 * z 2) +
        (2 * (toReal a.c0 * toReal a.c3_003) +
          2 * (toReal a.c1_0 * toReal a.c2_03) +
          2 * (toReal a.c2_00 * toReal a.c1_3)) * (z 0 * z 0 * z 3) +
        (2 * (toReal a.c0 * toReal a.c3_004) +
          2 * (toReal a.c1_0 * toReal a.c2_04) +
          2 * (toReal a.c2_00 * toReal a.c1_4)) * (z 0 * z 0 * z 4)
      set t3_1 :=
        (2 * (toReal a.c0 * toReal a.c3_011) +
          2 * (toReal a.c1_0 * toReal a.c2_11) +
          2 * (toReal a.c2_01 * toReal a.c1_1)) * (z 0 * z 1 * z 1) +
        (2 * (toReal a.c0 * toReal a.c3_012) +
          2 * (toReal a.c1_0 * toReal a.c2_12) +
          2 * (toReal a.c2_02 * toReal a.c1_1) +
          2 * (toReal a.c2_01 * toReal a.c1_2)) * (z 0 * z 1 * z 2) +
        (2 * (toReal a.c0 * toReal a.c3_013) +
          2 * (toReal a.c1_0 * toReal a.c2_13) +
          2 * (toReal a.c2_03 * toReal a.c1_1) +
          2 * (toReal a.c2_01 * toReal a.c1_3)) * (z 0 * z 1 * z 3) +
        (2 * (toReal a.c0 * toReal a.c3_014) +
          2 * (toReal a.c1_0 * toReal a.c2_14) +
          2 * (toReal a.c2_04 * toReal a.c1_1) +
          2 * (toReal a.c2_01 * toReal a.c1_4)) * (z 0 * z 1 * z 4) +
        (2 * (toReal a.c0 * toReal a.c3_022) +
          2 * (toReal a.c1_0 * toReal a.c2_22) +
          2 * (toReal a.c2_02 * toReal a.c1_2)) * (z 0 * z 2 * z 2)
      set t3_2 :=
        (2 * (toReal a.c0 * toReal a.c3_023) +
          2 * (toReal a.c1_0 * toReal a.c2_23) +
          2 * (toReal a.c2_03 * toReal a.c1_2) +
          2 * (toReal a.c2_02 * toReal a.c1_3)) * (z 0 * z 2 * z 3) +
        (2 * (toReal a.c0 * toReal a.c3_024) +
          2 * (toReal a.c1_0 * toReal a.c2_24) +
          2 * (toReal a.c2_04 * toReal a.c1_2) +
          2 * (toReal a.c2_02 * toReal a.c1_4)) * (z 0 * z 2 * z 4) +
        (2 * (toReal a.c0 * toReal a.c3_033) +
          2 * (toReal a.c1_0 * toReal a.c2_33) +
          2 * (toReal a.c2_03 * toReal a.c1_3)) * (z 0 * z 3 * z 3) +
        (2 * (toReal a.c0 * toReal a.c3_034) +
          2 * (toReal a.c1_0 * toReal a.c2_34) +
          2 * (toReal a.c2_04 * toReal a.c1_3) +
          2 * (toReal a.c2_03 * toReal a.c1_4)) * (z 0 * z 3 * z 4) +
        (2 * (toReal a.c0 * toReal a.c3_044) +
          2 * (toReal a.c1_0 * toReal a.c2_44) +
          2 * (toReal a.c2_04 * toReal a.c1_4)) * (z 0 * z 4 * z 4)
      set t3_3 :=
        (2 * (toReal a.c0 * toReal a.c3_111) +
          2 * (toReal a.c1_1 * toReal a.c2_11)) * (z 1 * z 1 * z 1) +
        (2 * (toReal a.c0 * toReal a.c3_112) +
          2 * (toReal a.c1_1 * toReal a.c2_12) +
          2 * (toReal a.c2_11 * toReal a.c1_2)) * (z 1 * z 1 * z 2) +
        (2 * (toReal a.c0 * toReal a.c3_113) +
          2 * (toReal a.c1_1 * toReal a.c2_13) +
          2 * (toReal a.c2_11 * toReal a.c1_3)) * (z 1 * z 1 * z 3) +
        (2 * (toReal a.c0 * toReal a.c3_114) +
          2 * (toReal a.c1_1 * toReal a.c2_14) +
          2 * (toReal a.c2_11 * toReal a.c1_4)) * (z 1 * z 1 * z 4) +
        (2 * (toReal a.c0 * toReal a.c3_122) +
          2 * (toReal a.c1_1 * toReal a.c2_22) +
          2 * (toReal a.c2_12 * toReal a.c1_2)) * (z 1 * z 2 * z 2)
      set t3_4 :=
        (2 * (toReal a.c0 * toReal a.c3_123) +
          2 * (toReal a.c1_1 * toReal a.c2_23) +
          2 * (toReal a.c2_13 * toReal a.c1_2) +
          2 * (toReal a.c2_12 * toReal a.c1_3)) * (z 1 * z 2 * z 3) +
        (2 * (toReal a.c0 * toReal a.c3_124) +
          2 * (toReal a.c1_1 * toReal a.c2_24) +
          2 * (toReal a.c2_14 * toReal a.c1_2) +
          2 * (toReal a.c2_12 * toReal a.c1_4)) * (z 1 * z 2 * z 4) +
        (2 * (toReal a.c0 * toReal a.c3_133) +
          2 * (toReal a.c1_1 * toReal a.c2_33) +
          2 * (toReal a.c2_13 * toReal a.c1_3)) * (z 1 * z 3 * z 3) +
        (2 * (toReal a.c0 * toReal a.c3_134) +
          2 * (toReal a.c1_1 * toReal a.c2_34) +
          2 * (toReal a.c2_14 * toReal a.c1_3) +
          2 * (toReal a.c2_13 * toReal a.c1_4)) * (z 1 * z 3 * z 4) +
        (2 * (toReal a.c0 * toReal a.c3_144) +
          2 * (toReal a.c1_1 * toReal a.c2_44) +
          2 * (toReal a.c2_14 * toReal a.c1_4)) * (z 1 * z 4 * z 4)
      set t3_5 :=
        (2 * (toReal a.c0 * toReal a.c3_222) +
          2 * (toReal a.c1_2 * toReal a.c2_22)) * (z 2 * z 2 * z 2) +
        (2 * (toReal a.c0 * toReal a.c3_223) +
          2 * (toReal a.c1_2 * toReal a.c2_23) +
          2 * (toReal a.c2_22 * toReal a.c1_3)) * (z 2 * z 2 * z 3) +
        (2 * (toReal a.c0 * toReal a.c3_224) +
          2 * (toReal a.c1_2 * toReal a.c2_24) +
          2 * (toReal a.c2_22 * toReal a.c1_4)) * (z 2 * z 2 * z 4) +
        (2 * (toReal a.c0 * toReal a.c3_233) +
          2 * (toReal a.c1_2 * toReal a.c2_33) +
          2 * (toReal a.c2_23 * toReal a.c1_3)) * (z 2 * z 3 * z 3) +
        (2 * (toReal a.c0 * toReal a.c3_234) +
          2 * (toReal a.c1_2 * toReal a.c2_34) +
          2 * (toReal a.c2_24 * toReal a.c1_3) +
          2 * (toReal a.c2_23 * toReal a.c1_4)) * (z 2 * z 3 * z 4)
      set t3_6 :=
        (2 * (toReal a.c0 * toReal a.c3_244) +
          2 * (toReal a.c1_2 * toReal a.c2_44) +
          2 * (toReal a.c2_24 * toReal a.c1_4)) * (z 2 * z 4 * z 4) +
        (2 * (toReal a.c0 * toReal a.c3_333) +
          2 * (toReal a.c1_3 * toReal a.c2_33)) * (z 3 * z 3 * z 3) +
        (2 * (toReal a.c0 * toReal a.c3_334) +
          2 * (toReal a.c1_3 * toReal a.c2_34) +
          2 * (toReal a.c2_33 * toReal a.c1_4)) * (z 3 * z 3 * z 4) +
        (2 * (toReal a.c0 * toReal a.c3_344) +
          2 * (toReal a.c1_3 * toReal a.c2_44) +
          2 * (toReal a.c2_34 * toReal a.c1_4)) * (z 3 * z 4 * z 4) +
        (2 * (toReal a.c0 * toReal a.c3_444) +
          2 * (toReal a.c1_4 * toReal a.c2_44)) * (z 4 * z 4 * z 4)
      have hsp : p.eval3 z - (t3_0 + t3_1 + t3_2 + t3_3 + t3_4 + t3_5 + t3_6) =
          (p.eval3_0 z - t3_0) + (p.eval3_1 z - t3_1) + (p.eval3_2 z - t3_2) +
          (p.eval3_3 z - t3_3) + (p.eval3_4 z - t3_4) + (p.eval3_5 z - t3_5) +
          (p.eval3_6 z - t3_6) := by dsimp only [TM3_5.eval3]; ring
      rw [hsp]
      have hs7 := abs_sum7_le (p.eval3_0 z - t3_0) (p.eval3_1 z - t3_1) (p.eval3_2 z - t3_2)
        (p.eval3_3 z - t3_3) (p.eval3_4 z - t3_4) (p.eval3_5 z - t3_5) (p.eval3_6 z - t3_6)
      linarith only [hs7, hd3_0, hd3_1, hd3_2, hd3_3, hd3_4, hd3_5, hd3_6, h220]
    have ht1 : |2 * (a.eval1 z * a.eval3 z)| ≤ 2 * radReal (rmulHi a.mag1 a.mag3) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul]
      have h := (mul_le_mul (a.eval1_abs_le hz) (a.eval3_abs_le hz)
        (abs_nonneg _) (radReal_nonneg _)).trans (le_rmulHi _ _)
      linarith only [h]
    have ht2 : |a.eval2 z * a.eval2 z| ≤ radReal (rmulHi a.mag2 a.mag2) := by
      rw [abs_mul]; exact (mul_le_mul (a.eval2_abs_le hz) (a.eval2_abs_le hz)
        (abs_nonneg _) (radReal_nonneg _)).trans (le_rmulHi _ _)
    have ht3 : |2 * (a.eval2 z * a.eval3 z)| ≤ 2 * radReal (rmulHi a.mag2 a.mag3) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul]
      have h := (mul_le_mul (a.eval2_abs_le hz) (a.eval3_abs_le hz)
        (abs_nonneg _) (radReal_nonneg _)).trans (le_rmulHi _ _)
      linarith only [h]
    have ht4 : |a.eval3 z * a.eval3 z| ≤ radReal (rmulHi a.mag3 a.mag3) := by
      rw [abs_mul]; exact (mul_le_mul (a.eval3_abs_le hz) (a.eval3_abs_le hz)
        (abs_nonneg _) (radReal_nonneg _)).trans (le_rmulHi _ _)
    have hre1 : |2 * (a.evalPoly z * (f z - a.evalPoly z))| ≤
        2 * radReal (rmulHi (a.mag0 + a.mag1 + a.mag2 + a.mag3) a.rad) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul]
      have h := (mul_le_mul (a.evalPoly_abs_le hz) (hra z hz)
        (abs_nonneg _) (radReal_nonneg _)).trans (le_rmulHi _ _)
      linarith only [h]
    have hre2 : |(f z - a.evalPoly z) * (f z - a.evalPoly z)| ≤ radReal (rmulHi a.rad a.rad) := by
      rw [abs_mul]; exact (mul_le_mul (hra z hz) (hra z hz)
        (abs_nonneg _) (radReal_nonneg _)).trans (le_rmulHi _ _)
    have hmaster : f z ^ 2 - p.evalPoly z =
        (-(p.eval0 - a.eval0 * a.eval0) - (p.eval1 z - 2 * (a.eval0 * a.eval1 z)) -
         (p.eval2 z - (2 * (a.eval0 * a.eval2 z) + a.eval1 z * a.eval1 z)) -
         (p.eval3 z - (2 * (a.eval0 * a.eval3 z) + 2 * (a.eval1 z * a.eval2 z)))) +
        (2 * (a.eval1 z * a.eval3 z) + a.eval2 z * a.eval2 z +
         2 * (a.eval2 z * a.eval3 z) + a.eval3 z * a.eval3 z) +
        (2 * (a.evalPoly z * (f z - a.evalPoly z)) +
         (f z - a.evalPoly z) * (f z - a.evalPoly z)) := by
      dsimp only [TM3_5.evalPoly]; ring
    change |f z ^ 2 - p.evalPoly z| ≤ radReal (tail + rem + 286)
    rw [hmaster]; dsimp only [tail, rem]
    have h2r (n : Nat) : radReal (2 * n) = 2 * radReal n := by
      unfold radReal; push_cast; ring
    simp only [radReal_add, h2r]
    have h286 : radReal 1 + radReal 10 + radReal 55 + radReal 220 = radReal 286 := by
      simp only [← radReal_add]
    have s_top := abs_add_le
      ((-(p.eval0 - a.eval0 * a.eval0) - (p.eval1 z - 2 * (a.eval0 * a.eval1 z)) -
        (p.eval2 z - (2 * (a.eval0 * a.eval2 z) + a.eval1 z * a.eval1 z)) -
        (p.eval3 z - (2 * (a.eval0 * a.eval3 z) + 2 * (a.eval1 z * a.eval2 z)))) +
       (2 * (a.eval1 z * a.eval3 z) + a.eval2 z * a.eval2 z +
        2 * (a.eval2 z * a.eval3 z) + a.eval3 z * a.eval3 z))
      (2 * (a.evalPoly z * (f z - a.evalPoly z)) +
        (f z - a.evalPoly z) * (f z - a.evalPoly z))
    have s_mid := abs_add_le
      (-(p.eval0 - a.eval0 * a.eval0) - (p.eval1 z - 2 * (a.eval0 * a.eval1 z)) -
        (p.eval2 z - (2 * (a.eval0 * a.eval2 z) + a.eval1 z * a.eval1 z)) -
        (p.eval3 z - (2 * (a.eval0 * a.eval3 z) + 2 * (a.eval1 z * a.eval2 z))))
      (2 * (a.eval1 z * a.eval3 z) + a.eval2 z * a.eval2 z +
        2 * (a.eval2 z * a.eval3 z) + a.eval3 z * a.eval3 z)
    have s_p1 := abs_sub
      (-(p.eval0 - a.eval0 * a.eval0) - (p.eval1 z - 2 * (a.eval0 * a.eval1 z)) -
        (p.eval2 z - (2 * (a.eval0 * a.eval2 z) + a.eval1 z * a.eval1 z)))
      (p.eval3 z - (2 * (a.eval0 * a.eval3 z) + 2 * (a.eval1 z * a.eval2 z)))
    have s_p2 := abs_sub
      (-(p.eval0 - a.eval0 * a.eval0) - (p.eval1 z - 2 * (a.eval0 * a.eval1 z)))
      (p.eval2 z - (2 * (a.eval0 * a.eval2 z) + a.eval1 z * a.eval1 z))
    have s_p3 := abs_sub (-(p.eval0 - a.eval0 * a.eval0)) (p.eval1 z - 2 * (a.eval0 * a.eval1 z))
    rw [abs_neg] at s_p3
    have s_t1 := abs_add_le
      (2 * (a.eval1 z * a.eval3 z) + a.eval2 z * a.eval2 z + 2 * (a.eval2 z * a.eval3 z))
      (a.eval3 z * a.eval3 z)
    have s_t2 := abs_add_le
      (2 * (a.eval1 z * a.eval3 z) + a.eval2 z * a.eval2 z) (2 * (a.eval2 z * a.eval3 z))
    have s_t3 := abs_add_le (2 * (a.eval1 z * a.eval3 z)) (a.eval2 z * a.eval2 z)
    have s_r := abs_add_le (2 * (a.evalPoly z * (f z - a.evalPoly z)))
      ((f z - a.evalPoly z) * (f z - a.evalPoly z))
    linarith only [s_top, s_mid, s_p1, s_p2, s_p3, s_t1, s_t2, s_t3, s_r,
      hd0, hd1, hd2, hd3, ht1, ht2, ht3, ht4, hre1, hre2, h286]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    exact TM3_5.top_sound _

theorem TM3_5.compT3_sound {t : TM3_5} {f : (Fin 5 → ℝ) → ℝ} {φ : ℝ → ℝ}
    {m : Nat} {c0 c1 c2 c3 rem : MIv} {g0 g1 g2 g3 : ℝ}
    (ht : t.Mem f) (hc0 : c0.Mem g0) (hc1 : c1.Mem g1) (hc2 : c2.Mem g2) (hc3 : c3.Mem g3)
    (hrem : ∀ z : Fin 5 → ℝ, (∀ i, |z i| ≤ 1) →
      rem.Mem (φ (f z) - (g0 + g1 * (f z - toReal m) + g2 * (f z - toReal m) ^ 2 +
        g3 * (f z - toReal m) ^ 3))) :
    (t.compT3 m c0 c1 c2 c3 rem).Mem (fun z => φ (f z)) := by
  have hd : (t.sub (TM3_5.const m)).Mem (fun z => f z - toReal m) :=
    TM3_5.sub_sound ht (TM3_5.const_sound m)
  have hd2 : (t.sub (TM3_5.const m)).sq.Mem (fun z => (f z - toReal m) ^ 2) :=
    TM3_5.sq_sound hd
  have hd3 : ((t.sub (TM3_5.const m)).sq.mul (t.sub (TM3_5.const m))).Mem
      (fun z => (f z - toReal m) ^ 3) := by
    have h := TM3_5.mul_sound hd2 hd
    have hfun : (fun z => (f z - toReal m) ^ 2 * (f z - toReal m)) =
        fun z => (f z - toReal m) ^ 3 := by funext z; ring
    rwa [hfun] at h
  have hp0 := TM3_5.fromIv_sound (f := fun _ => g0) (fun _ _ => hc0)
  have hp1 := TM3_5.mul_sound (TM3_5.fromIv_sound (f := fun _ => g1) (fun _ _ => hc1)) hd
  have hp2 := TM3_5.mul_sound (TM3_5.fromIv_sound (f := fun _ => g2) (fun _ _ => hc2)) hd2
  have hp3 := TM3_5.mul_sound (TM3_5.fromIv_sound (f := fun _ => g3) (fun _ _ => hc3)) hd3
  have hpr := TM3_5.fromIv_sound hrem
  have hall := TM3_5.add_sound (TM3_5.add_sound (TM3_5.add_sound (TM3_5.add_sound hp0 hp1) hp2)
    hp3) hpr
  have hfun : (fun z => g0 + g1 * (f z - toReal m) + g2 * (f z - toReal m) ^ 2 +
      g3 * (f z - toReal m) ^ 3 +
      (φ (f z) - (g0 + g1 * (f z - toReal m) + g2 * (f z - toReal m) ^ 2 +
        g3 * (f z - toReal m) ^ 3))) = fun z => φ (f z) := by
    funext z; ring
  simpa only [TM3_5.compT3, hfun] using hall

private lemma invT3Iv_sound {im1 im2 im3 im4 mIv xIv : MIv} {m x : ℝ}
    (hm1 : im1.Mem m⁻¹) (hm2 : im2.Mem (m⁻¹ ^ 2)) (hm3 : im3.Mem (m⁻¹ ^ 3))
    (hm4 : im4.Mem (m⁻¹ ^ 4)) (hm : mIv.Mem m) (hx : xIv.Mem x) :
    (invT3Iv im1 im2 im3 im4 mIv xIv).Mem (Protect4.invT3 m x) := by
  have heq : Protect4.invT3 m x =
      m⁻¹ - (x - m) * m⁻¹ ^ 2 + (x - m) ^ 2 * m⁻¹ ^ 3 - ((x - m) ^ 2 * (x - m)) * m⁻¹ ^ 4 := by
    unfold Protect4.invT3; ring
  rw [heq]
  have hd := MIv.sub_sound hx hm
  have hd2 := MIv.sq_sound hd
  exact MIv.sub_sound (MIv.add_sound (MIv.sub_sound hm1 (MIv.mul_sound hd hm2))
    (MIv.mul_sound hd2 hm3)) (MIv.mul_sound (MIv.mul_sound hd2 hd) hm4)

theorem TM3_5.inv_sound {t : TM3_5} {f : (Fin 5 → ℝ) → ℝ} (ht : t.Mem f) :
    t.inv.Mem (fun z => (f z)⁻¹) := by
  intro hok
  unfold TM3_5.inv at hok ⊢
  set I := t.bound
  by_cases h1 : (t.ok && I.ok && (BIAS + 1).ble I.lo && I.lo.ble t.c0 && t.c0.ble I.hi) = true
  · simp only [h1, ↓reduceIte] at hok ⊢
    simp only [Bool.and_eq_true, Nat.ble_eq] at h1
    rcases h1 with ⟨⟨⟨⟨_, hIok⟩, hlo_pos⟩, hlo_c0⟩, hc0_hi⟩
    set mIv := MIv.const t.c0; set aIv := MIv.const I.lo; set bIv := MIv.const I.hi
    set im1 := mIv.inv; set im2 := im1.sq; set im3 := im2.mul im1; set im4 := im2.sq
    set ra := aIv.inv.sub (invT3Iv im1 im2 im3 im4 mIv aIv)
    set rb := bIv.inv.sub (invT3Iv im1 im2 im3 im4 mIv bIv)
    set rem := (MIv.const ZERO).join (ra.join rb)
    set m := toReal t.c0; set a := toReal I.lo; set b := toReal I.hi
    have ha_pos : 0 < a := by
      have : toReal ZERO < toReal I.lo := toReal_lt_toReal (by change BIAS < I.lo; omega)
      rwa [toReal_zero] at this
    have ham : a ≤ m := toReal_mono hlo_c0
    have hmb : m ≤ b := toReal_mono hc0_hi
    have hm_Iv : mIv.Mem m := MIv.const_sound t.c0
    have ha_Iv : aIv.Mem a := MIv.const_sound I.lo
    have hb_Iv : bIv.Mem b := MIv.const_sound I.hi
    have him1 : im1.Mem m⁻¹ := MIv.inv_sound hm_Iv
    have him2 : im2.Mem (m⁻¹ ^ 2) := MIv.sq_sound him1
    have him3 : im3.Mem (m⁻¹ ^ 3) := by
      have h := MIv.mul_sound him2 him1
      have heq : m⁻¹ ^ 2 * m⁻¹ = m⁻¹ ^ 3 := by ring
      rwa [heq] at h
    have him4 : im4.Mem (m⁻¹ ^ 4) := by
      have h := MIv.sq_sound him2
      have heq : (m⁻¹ ^ 2) ^ 2 = m⁻¹ ^ 4 := by ring
      rwa [heq] at h
    have hra : ra.Mem (a⁻¹ - Protect4.invT3 m a) :=
      MIv.sub_sound (MIv.inv_sound ha_Iv) (invT3Iv_sound him1 him2 him3 him4 hm_Iv ha_Iv)
    have hrb : rb.Mem (b⁻¹ - Protect4.invT3 m b) :=
      MIv.sub_sound (MIv.inv_sound hb_Iv) (invT3Iv_sound him1 him2 him3 him4 hm_Iv hb_Iv)
    have hz0 : (MIv.const ZERO).Mem 0 := by rw [← toReal_zero]; exact MIv.const_sound ZERO
    have hcomp := TM3_5.compT3_sound (φ := fun x => x⁻¹) (m := t.c0) (rem := rem)
      (g0 := m⁻¹) (g1 := -(m⁻¹ ^ 2)) (g2 := m⁻¹ ^ 3) (g3 := -(m⁻¹ ^ 4))
      ht him1 (MIv.neg_sound him2) him3 (MIv.neg_sound him4) ?_
    · exact hcomp hok
    · intro z hz
      rcases t.bound_sound ht hz hIok with ⟨_, _, hat, htb⟩
      have hbd := Protect4.inv_sub_invT3_bounds ha_pos ham hmb hat htb
      have hteq : m⁻¹ + -(m⁻¹ ^ 2) * (f z - m) + m⁻¹ ^ 3 * (f z - m) ^ 2 +
          -(m⁻¹ ^ 4) * (f z - m) ^ 3 = Protect4.invT3 m (f z) := by
        unfold Protect4.invT3; ring
      rw [hteq]
      have hmax : (ra.join rb).Mem (max (a⁻¹ - Protect4.invT3 m a) (b⁻¹ - Protect4.invT3 m b)) := by
        rcases le_total (a⁻¹ - Protect4.invT3 m a) (b⁻¹ - Protect4.invT3 m b) with h | h
        · rw [max_eq_right h]; exact MIv.join_sound_right hrb
        · rw [max_eq_left h]; exact MIv.join_sound_left hra
      exact MIv.join_sound_between hz0 hmax hbd.1 hbd.2
  · simp [h1, TM3_5.top] at hok

private lemma invCubeT3Iv_sound {c0 c1 c2 c3 mIv xIv : MIv} {m x : ℝ}
    (h0 : c0.Mem (m⁻¹ ^ 3)) (h1 : c1.Mem (-(3 * m⁻¹ ^ 4))) (h2 : c2.Mem (6 * m⁻¹ ^ 5))
    (h3 : c3.Mem (-(10 * m⁻¹ ^ 6))) (hm : mIv.Mem m) (hx : xIv.Mem x) :
    (invCubeT3Iv c0 c1 c2 c3 mIv xIv).Mem (Protect4.invCubeT3 m x) := by
  have heq : Protect4.invCubeT3 m x =
      m⁻¹ ^ 3 + -(3 * m⁻¹ ^ 4) * (x - m) + (6 * m⁻¹ ^ 5) * (x - m) ^ 2 +
      -(10 * m⁻¹ ^ 6) * ((x - m) ^ 2 * (x - m)) := by
    unfold Protect4.invCubeT3; ring
  rw [heq]
  have hd := MIv.sub_sound hx hm
  have hd2 := MIv.sq_sound hd
  exact MIv.add_sound (MIv.add_sound (MIv.add_sound h0 (MIv.mul_sound h1 hd))
    (MIv.mul_sound h2 hd2)) (MIv.mul_sound h3 (MIv.mul_sound hd2 hd))

theorem TM3_5.invCube_sound {t : TM3_5} {f : (Fin 5 → ℝ) → ℝ} (ht : t.Mem f) :
    t.invCube.Mem (fun z => (f z)⁻¹ ^ 3) := by
  intro hok
  unfold TM3_5.invCube at hok ⊢
  set I := t.bound
  by_cases h1 : (t.ok && I.ok && (BIAS + 1).ble I.lo && I.lo.ble t.c0 && t.c0.ble I.hi) = true
  · simp only [h1, ↓reduceIte] at hok ⊢
    simp only [Bool.and_eq_true, Nat.ble_eq] at h1
    rcases h1 with ⟨⟨⟨⟨_, hIok⟩, hlo_pos⟩, hlo_c0⟩, hc0_hi⟩
    set mIv := MIv.const t.c0; set aIv := MIv.const I.lo; set bIv := MIv.const I.hi
    set im1 := mIv.inv; set im3 := mIv.invCube; set im4 := im3.mul im1
    set im5 := im4.mul im1; set im6 := im3.sq
    set c1 := ((MIv.const (BIAS + 3 * SCALE)).mul im4).neg
    set c2 := (MIv.const (BIAS + 6 * SCALE)).mul im5
    set c3 := ((MIv.const (BIAS + 10 * SCALE)).mul im6).neg
    set ra := aIv.invCube.sub (invCubeT3Iv im3 c1 c2 c3 mIv aIv)
    set rb := bIv.invCube.sub (invCubeT3Iv im3 c1 c2 c3 mIv bIv)
    set rem := (MIv.const ZERO).join (ra.join rb)
    set m := toReal t.c0; set a := toReal I.lo; set b := toReal I.hi
    have ha_pos : 0 < a := by
      have : toReal ZERO < toReal I.lo := toReal_lt_toReal (by change BIAS < I.lo; omega)
      rwa [toReal_zero] at this
    have ham : a ≤ m := toReal_mono hlo_c0
    have hmb : m ≤ b := toReal_mono hc0_hi
    have hm_Iv : mIv.Mem m := MIv.const_sound t.c0
    have ha_Iv : aIv.Mem a := MIv.const_sound I.lo
    have hb_Iv : bIv.Mem b := MIv.const_sound I.hi
    have him1 : im1.Mem m⁻¹ := MIv.inv_sound hm_Iv
    have him3 : im3.Mem (m⁻¹ ^ 3) := MIv.invCube_sound hm_Iv
    have him4 : im4.Mem (m⁻¹ ^ 4) := by
      have h := MIv.mul_sound him3 him1
      have heq : m⁻¹ ^ 3 * m⁻¹ = m⁻¹ ^ 4 := by ring
      rwa [heq] at h
    have him5 : im5.Mem (m⁻¹ ^ 5) := by
      have h := MIv.mul_sound him4 him1
      have heq : m⁻¹ ^ 4 * m⁻¹ = m⁻¹ ^ 5 := by ring
      rwa [heq] at h
    have him6 : im6.Mem (m⁻¹ ^ 6) := by
      have h := MIv.sq_sound him3
      have heq : (m⁻¹ ^ 3) ^ 2 = m⁻¹ ^ 6 := by ring
      rwa [heq] at h
    have hk3 : (MIv.const (BIAS + 3 * SCALE)).Mem 3 := by
      have h : toReal (BIAS + 3 * SCALE) = 3 := by
        unfold toReal; push_cast; field_simp [scale_ne_zero]; ring
      rw [← h]; exact MIv.const_sound _
    have hk6 : (MIv.const (BIAS + 6 * SCALE)).Mem 6 := by
      have h : toReal (BIAS + 6 * SCALE) = 6 := by
        unfold toReal; push_cast; field_simp [scale_ne_zero]; ring
      rw [← h]; exact MIv.const_sound _
    have hk10 : (MIv.const (BIAS + 10 * SCALE)).Mem 10 := by
      have h : toReal (BIAS + 10 * SCALE) = 10 := by
        unfold toReal; push_cast; field_simp [scale_ne_zero]; ring
      rw [← h]; exact MIv.const_sound _
    have hc1 : c1.Mem (-(3 * m⁻¹ ^ 4)) := MIv.neg_sound (MIv.mul_sound hk3 him4)
    have hc2 : c2.Mem (6 * m⁻¹ ^ 5) := MIv.mul_sound hk6 him5
    have hc3 : c3.Mem (-(10 * m⁻¹ ^ 6)) := MIv.neg_sound (MIv.mul_sound hk10 him6)
    have hra : ra.Mem (a⁻¹ ^ 3 - Protect4.invCubeT3 m a) :=
      MIv.sub_sound (MIv.invCube_sound ha_Iv) (invCubeT3Iv_sound him3 hc1 hc2 hc3 hm_Iv ha_Iv)
    have hrb : rb.Mem (b⁻¹ ^ 3 - Protect4.invCubeT3 m b) :=
      MIv.sub_sound (MIv.invCube_sound hb_Iv) (invCubeT3Iv_sound him3 hc1 hc2 hc3 hm_Iv hb_Iv)
    have hz0 : (MIv.const ZERO).Mem 0 := by rw [← toReal_zero]; exact MIv.const_sound ZERO
    have hcomp := TM3_5.compT3_sound (φ := fun x => x⁻¹ ^ 3) (m := t.c0) (rem := rem)
      (g0 := m⁻¹ ^ 3) (g1 := -(3 * m⁻¹ ^ 4)) (g2 := 6 * m⁻¹ ^ 5) (g3 := -(10 * m⁻¹ ^ 6))
      ht him3 hc1 hc2 hc3 ?_
    · exact hcomp hok
    · intro z hz
      rcases t.bound_sound ht hz hIok with ⟨_, _, hat, htb⟩
      have hbd := Protect4.invCube_sub_invCubeT3_bounds ha_pos ham hmb hat htb
      have hteq : m⁻¹ ^ 3 + -(3 * m⁻¹ ^ 4) * (f z - m) + (6 * m⁻¹ ^ 5) * (f z - m) ^ 2 +
          -(10 * m⁻¹ ^ 6) * (f z - m) ^ 3 = Protect4.invCubeT3 m (f z) := by
        unfold Protect4.invCubeT3; ring
      rw [hteq]
      have hmax : (ra.join rb).Mem
          (max (a⁻¹ ^ 3 - Protect4.invCubeT3 m a) (b⁻¹ ^ 3 - Protect4.invCubeT3 m b)) := by
        rcases le_total (a⁻¹ ^ 3 - Protect4.invCubeT3 m a)
          (b⁻¹ ^ 3 - Protect4.invCubeT3 m b) with h | h
        · rw [max_eq_right h]; exact MIv.join_sound_right hrb
        · rw [max_eq_left h]; exact MIv.join_sound_left hra
      exact MIv.join_sound_between hz0 hmax hbd.1 hbd.2
  · simp [h1, TM3_5.top] at hok

private lemma sqrtT3Iv_sound {c0 c1 c2 c3 mIv xIv : MIv} {m x : ℝ}
    (h0 : c0.Mem (Real.sqrt m)) (h1 : c1.Mem ((2 * Real.sqrt m)⁻¹))
    (h2 : c2.Mem (-((8 * Real.sqrt m * m)⁻¹)))
    (h3 : c3.Mem ((16 * Real.sqrt m * m ^ 2)⁻¹))
    (hm : mIv.Mem m) (hx : xIv.Mem x) :
    (sqrtT3Iv c0 c1 c2 c3 mIv xIv).Mem (Protect4.sqrtT3 m x) := by
  have heq : Protect4.sqrtT3 m x =
      Real.sqrt m + (2 * Real.sqrt m)⁻¹ * (x - m) +
      -((8 * Real.sqrt m * m)⁻¹) * (x - m) ^ 2 +
      (16 * Real.sqrt m * m ^ 2)⁻¹ * ((x - m) ^ 2 * (x - m)) := by
    unfold Protect4.sqrtT3; ring
  rw [heq]
  have hd := MIv.sub_sound hx hm
  have hd2 := MIv.sq_sound hd
  exact MIv.add_sound (MIv.add_sound (MIv.add_sound h0 (MIv.mul_sound h1 hd))
    (MIv.mul_sound h2 hd2)) (MIv.mul_sound h3 (MIv.mul_sound hd2 hd))

theorem TM3_5.sqrtExact_sound {t : TM3_5} {f : (Fin 5 → ℝ) → ℝ} (ht : t.Mem f)
    (hnn : ∀ z : Fin 5 → ℝ, (∀ i, |z i| ≤ 1) → 0 ≤ f z) :
    t.sqrtExact.Mem (fun z => Real.sqrt (f z)) := by
  intro hok
  unfold TM3_5.sqrtExact at hok ⊢
  set I := t.bound
  by_cases h1 : (t.ok && I.ok && (BIAS + 1).ble I.hi) = true
  · simp only [h1, ↓reduceIte] at hok ⊢
    simp only [Bool.and_eq_true, Nat.ble_eq] at h1
    rcases h1 with ⟨⟨_, hIok⟩, _⟩
    set aN := if BIAS.ble I.lo then I.lo else BIAS
    set bN := I.hi
    set mN := if (BIAS + 1).ble t.c0 && aN.ble t.c0 && t.c0.ble bN then t.c0
              else (aN + bN + 1) >>> 1
    by_cases h2 : ((BIAS + 1).ble mN && aN.ble mN && mN.ble bN) = true
    · simp only [h2, ↓reduceIte] at hok ⊢
      simp only [Bool.and_eq_true, Nat.ble_eq] at h2
      rcases h2 with ⟨⟨hm_posN, hamN⟩, hmbN⟩
      set mIv := MIv.const mN; set aIv := MIv.const aN; set bIv := MIv.const bN
      set sm := mIv.sqrt
      set c1 := ((MIv.const (BIAS + 2 * SCALE)).mul sm).inv
      set c2 := (((MIv.const (BIAS + 8 * SCALE)).mul sm).mul mIv).inv.neg
      set c3 := (((MIv.const (BIAS + 16 * SCALE)).mul sm).mul mIv.sq).inv
      set ra := aIv.sqrt.sub (sqrtT3Iv sm c1 c2 c3 mIv aIv)
      set rb := bIv.sqrt.sub (sqrtT3Iv sm c1 c2 c3 mIv bIv)
      set rem := (ra.join rb).join (MIv.const ZERO)
      set m := toReal mN; set a := toReal aN; set b := toReal bN
      have ha_nn : 0 ≤ a := by
        dsimp [a, aN]
        split_ifs with hge
        · rw [← toReal_zero]; exact toReal_mono (Nat.ble_eq.mp hge)
        · rw [toReal_zero]
      have hm_pos : 0 < m := by
        have : toReal ZERO < toReal mN := toReal_lt_toReal (by change BIAS < mN; omega)
        rwa [toReal_zero] at this
      have ham : a ≤ m := toReal_mono hamN
      have hmb : m ≤ b := toReal_mono hmbN
      have hb_nn : 0 ≤ b := (ha_nn.trans ham).trans hmb
      have hm_Iv : mIv.Mem m := MIv.const_sound mN
      have ha_Iv : aIv.Mem a := MIv.const_sound aN
      have hb_Iv : bIv.Mem b := MIv.const_sound bN
      have hsm : sm.Mem (Real.sqrt m) := MIv.sqrt_sound hm_Iv hm_pos.le
      have hk2 : (MIv.const (BIAS + 2 * SCALE)).Mem 2 := by
        have h : toReal (BIAS + 2 * SCALE) = 2 := by
          unfold toReal; push_cast; field_simp [scale_ne_zero]; ring
        rw [← h]; exact MIv.const_sound _
      have hk8 : (MIv.const (BIAS + 8 * SCALE)).Mem 8 := by
        have h : toReal (BIAS + 8 * SCALE) = 8 := by
          unfold toReal; push_cast; field_simp [scale_ne_zero]; ring
        rw [← h]; exact MIv.const_sound _
      have hk16 : (MIv.const (BIAS + 16 * SCALE)).Mem 16 := by
        have h : toReal (BIAS + 16 * SCALE) = 16 := by
          unfold toReal; push_cast; field_simp [scale_ne_zero]; ring
        rw [← h]; exact MIv.const_sound _
      have hc1 : c1.Mem ((2 * Real.sqrt m)⁻¹) := MIv.inv_sound (MIv.mul_sound hk2 hsm)
      have hc2 : c2.Mem (-((8 * Real.sqrt m * m)⁻¹)) :=
        MIv.neg_sound (MIv.inv_sound (MIv.mul_sound (MIv.mul_sound hk8 hsm) hm_Iv))
      have hc3 : c3.Mem ((16 * Real.sqrt m * m ^ 2)⁻¹) :=
        MIv.inv_sound (MIv.mul_sound (MIv.mul_sound hk16 hsm) (MIv.sq_sound hm_Iv))
      have hra : ra.Mem (Real.sqrt a - Protect4.sqrtT3 m a) :=
        MIv.sub_sound (MIv.sqrt_sound ha_Iv ha_nn) (sqrtT3Iv_sound hsm hc1 hc2 hc3 hm_Iv ha_Iv)
      have hrb : rb.Mem (Real.sqrt b - Protect4.sqrtT3 m b) :=
        MIv.sub_sound (MIv.sqrt_sound hb_Iv hb_nn) (sqrtT3Iv_sound hsm hc1 hc2 hc3 hm_Iv hb_Iv)
      have hz0 : (MIv.const ZERO).Mem 0 := by rw [← toReal_zero]; exact MIv.const_sound ZERO
      have hcomp := TM3_5.compT3_sound (φ := Real.sqrt) (m := mN) (rem := rem)
        (g0 := Real.sqrt m) (g1 := (2 * Real.sqrt m)⁻¹)
        (g2 := -((8 * Real.sqrt m * m)⁻¹)) (g3 := (16 * Real.sqrt m * m ^ 2)⁻¹)
        ht hsm hc1 hc2 hc3 ?_
      · exact hcomp hok
      · intro z hz
        rcases t.bound_sound ht hz hIok with ⟨_, _, hlo, htb⟩
        have hat : a ≤ f z := by
          dsimp [a, aN]
          split_ifs
          · exact hlo
          · rw [toReal_zero]; exact hnn z hz
        have hbd := Protect4.sqrt_sub_sqrtT3_bounds ha_nn hm_pos ham hmb hat htb
        have hteq : Real.sqrt m + (2 * Real.sqrt m)⁻¹ * (f z - m) +
            -((8 * Real.sqrt m * m)⁻¹) * (f z - m) ^ 2 +
            (16 * Real.sqrt m * m ^ 2)⁻¹ * (f z - m) ^ 3 = Protect4.sqrtT3 m (f z) := by
          unfold Protect4.sqrtT3; ring
        rw [hteq]
        have hmin : (ra.join rb).Mem
            (min (Real.sqrt a - Protect4.sqrtT3 m a) (Real.sqrt b - Protect4.sqrtT3 m b)) := by
          rcases le_total (Real.sqrt a - Protect4.sqrtT3 m a)
            (Real.sqrt b - Protect4.sqrtT3 m b) with h | h
          · rw [min_eq_left h]; exact MIv.join_sound_left hra
          · rw [min_eq_right h]; exact MIv.join_sound_right hrb
        exact MIv.join_sound_between hmin hz0 hbd.1 hbd.2
    · simp [h2, TM3_5.top] at hok
  · simp [h1, TM3_5.top] at hok

/-! #### Soundness of Zero-Multiplication Dyadic Sub-Box Restriction (`restrictHalf`) -/

private lemma TM3_5.swapAxis_allInRange (t : TM3_5) (ax : Fin 5) (h : t.allInRange = true) :
    (t.swapAxis ax).allInRange = true := by
  rcases TM3_5.allInRange_split h with ⟨r0, r1, r2, r3⟩
  rcases TM3_5.range1_unpack r1 with ⟨a1_0, a1_1, a1_2, a1_3, a1_4⟩
  rcases TM3_5.range2_0_unpack r2 with ⟨a2_0_0, a2_0_1, a2_0_2, a2_0_3, a2_0_4⟩
  rcases TM3_5.range2_1_unpack r2 with ⟨a2_1_0, a2_1_1, a2_1_2, a2_1_3, a2_1_4⟩
  rcases TM3_5.range2_2_unpack r2 with ⟨a2_2_0, a2_2_1, a2_2_2, a2_2_3, a2_2_4⟩
  rcases TM3_5.range3_0_unpack r3 with ⟨a3_0_0, a3_0_1, a3_0_2, a3_0_3, a3_0_4⟩
  rcases TM3_5.range3_1_unpack r3 with ⟨a3_1_0, a3_1_1, a3_1_2, a3_1_3, a3_1_4⟩
  rcases TM3_5.range3_2_unpack r3 with ⟨a3_2_0, a3_2_1, a3_2_2, a3_2_3, a3_2_4⟩
  rcases TM3_5.range3_3_unpack r3 with ⟨a3_3_0, a3_3_1, a3_3_2, a3_3_3, a3_3_4⟩
  rcases TM3_5.range3_4_unpack r3 with ⟨a3_4_0, a3_4_1, a3_4_2, a3_4_3, a3_4_4⟩
  rcases TM3_5.range3_5_unpack r3 with ⟨a3_5_0, a3_5_1, a3_5_2, a3_5_3, a3_5_4⟩
  rcases TM3_5.range3_6_unpack r3 with ⟨a3_6_0, a3_6_1, a3_6_2, a3_6_3, a3_6_4⟩
  change inRange t.c0 = true at r0
  fin_cases ax
  · exact h
  all_goals
    simp only [TM3_5.swapAxis, TM3_5.allInRange, TM3_5.allInRange0, TM3_5.allInRange1,
      TM3_5.allInRange2, TM3_5.allInRange2_0, TM3_5.allInRange2_1, TM3_5.allInRange2_2,
      TM3_5.allInRange3, TM3_5.allInRange3_0, TM3_5.allInRange3_1, TM3_5.allInRange3_2,
      TM3_5.allInRange3_3, TM3_5.allInRange3_4, TM3_5.allInRange3_5, TM3_5.allInRange3_6,
      Bool.and_eq_true]
    simp only [r0, a1_0, a1_1, a1_2, a1_3, a1_4,
      a2_0_0, a2_0_1, a2_0_2, a2_0_3, a2_0_4, a2_1_0, a2_1_1, a2_1_2, a2_1_3, a2_1_4,
      a2_2_0, a2_2_1, a2_2_2, a2_2_3, a2_2_4,
      a3_0_0, a3_0_1, a3_0_2, a3_0_3, a3_0_4, a3_1_0, a3_1_1, a3_1_2, a3_1_3, a3_1_4,
      a3_2_0, a3_2_1, a3_2_2, a3_2_3, a3_2_4, a3_3_0, a3_3_1, a3_3_2, a3_3_3, a3_3_4,
      a3_4_0, a3_4_1, a3_4_2, a3_4_3, a3_4_4, a3_5_0, a3_5_1, a3_5_2, a3_5_3, a3_5_4,
      a3_6_0, a3_6_1, a3_6_2, a3_6_3, a3_6_4, and_self]

private lemma TM3_5.swapAxis_evalPoly (t : TM3_5) (ax : Fin 5) (z : Fin 5 → ℝ) :
    (t.swapAxis ax).evalPoly z = t.evalPoly (fun i => z (Equiv.swap (0 : Fin 5) ax i)) := by
  have step (k : Fin 5) (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) :
      (t.swapAxis k).evalPoly z = t.evalPoly (fun i => z (Equiv.swap (0 : Fin 5) k i)) := by
    rcases hk with rfl | rfl | rfl | rfl <;>
    · simp only [TM3_5.swapAxis, TM3_5.evalPoly, TM3_5.eval0, TM3_5.eval1, TM3_5.eval2,
        TM3_5.eval2_0, TM3_5.eval2_1, TM3_5.eval2_2, TM3_5.eval3, TM3_5.eval3_0, TM3_5.eval3_1,
        TM3_5.eval3_2, TM3_5.eval3_3, TM3_5.eval3_4, TM3_5.eval3_5, TM3_5.eval3_6,
        Equiv.swap_apply_def, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      ring
  fin_cases ax
  · simp [TM3_5.swapAxis]
  · exact step 1 (Or.inl rfl)
  · exact step 2 (Or.inr (Or.inl rfl))
  · exact step 3 (Or.inr (Or.inr (Or.inl rfl)))
  · exact step 4 (Or.inr (Or.inr (Or.inr rfl)))

lemma TM3_5.swapAxis_sound {t : TM3_5} {f : (Fin 5 → ℝ) → ℝ} (ax : Fin 5) (ht : t.Mem f) :
    (t.swapAxis ax).Mem (fun z => f (fun i => z (Equiv.swap (0 : Fin 5) ax i))) := by
  intro hok
  have htok : t.ok = true := by fin_cases ax <;> simpa [TM3_5.swapAxis] using hok
  rcases ht htok with ⟨hr, hrad⟩
  refine ⟨t.swapAxis_allInRange ax hr, fun z hz => ?_⟩
  have hrad_eq : (t.swapAxis ax).rad = t.rad := by fin_cases ax <;> rfl
  rw [t.swapAxis_evalPoly ax z, hrad_eq]
  exact hrad (fun i => z (Equiv.swap (0 : Fin 5) ax i)) (fun i => hz _)

private lemma rh_shr_err (k : Nat) {a : Nat} (ha : inRange a = true) :
    |toReal (nshr a k) - toReal a / (2 : ℝ) ^ k| ≤ radReal 1 := (nshr_err k ha).2

private lemma rh_sshr_err (right : Bool) (k : Nat) {a : Nat} (ha : inRange a = true) :
    |toReal (nsign right (nshr a k)) -
      (if right then (1 : ℝ) else -1) * (toReal a / (2 : ℝ) ^ k)| ≤ radReal 1 := by
  have ⟨hr, he⟩ := nshr_err k ha
  have ⟨_, hs⟩ := nsign_props right hr
  rw [hs]
  have h1 : (if right then (1 : ℝ) else -1) * toReal (nshr a k) -
      (if right then (1 : ℝ) else -1) * (toReal a / (2 : ℝ) ^ k) =
      (if right then (1 : ℝ) else -1) * (toReal (nshr a k) - toReal a / (2 : ℝ) ^ k) := by ring
  rw [h1, abs_mul]
  have habs : |(if right then (1 : ℝ) else -1)| = 1 := by cases right <;> norm_num
  rw [habs, one_mul]; exact he

private lemma rh_add_sshr_err (right : Bool) (k : Nat) {a b : Nat}
    (ha : inRange a = true) (hb : inRange b = true) :
    |toReal (nadd a (nsign right (nshr b k))) -
      (toReal a + (if right then (1 : ℝ) else -1) * (toReal b / (2 : ℝ) ^ k))| ≤ radReal 1 := by
  have ⟨hr, _⟩ := nshr_err k hb
  have ⟨hrs, _⟩ := nsign_props right hr
  rw [nadd_toReal (nadd_valid_of_inRange ha hrs)]
  have he := rh_sshr_err right k hb
  have h1 : toReal a + toReal (nsign right (nshr b k)) -
      (toReal a + (if right then (1 : ℝ) else -1) * (toReal b / (2 : ℝ) ^ k)) =
      toReal (nsign right (nshr b k)) -
        (if right then (1 : ℝ) else -1) * (toReal b / (2 : ℝ) ^ k) := by ring
  rw [h1]; exact he

private lemma rh_shr_add_sshr_err (right : Bool) (k1 k2 : Nat) {a b : Nat}
    (ha : inRange a = true) (hb : inRange b = true) :
    |toReal (nadd (nshr a k1) (nsign right (nshr b k2))) -
      (toReal a / (2 : ℝ) ^ k1 +
        (if right then (1 : ℝ) else -1) * (toReal b / (2 : ℝ) ^ k2))| ≤ radReal 2 := by
  have ⟨hr1, he1⟩ := nshr_err k1 ha
  have ⟨hr2, _⟩ := nshr_err k2 hb
  have ⟨hrs2, _⟩ := nsign_props right hr2
  rw [nadd_toReal (nadd_valid_of_inRange hr1 hrs2)]
  have he2 := rh_sshr_err right k2 hb
  have h1 : toReal (nshr a k1) + toReal (nsign right (nshr b k2)) -
      (toReal a / (2 : ℝ) ^ k1 +
        (if right then (1 : ℝ) else -1) * (toReal b / (2 : ℝ) ^ k2)) =
      (toReal (nshr a k1) - toReal a / (2 : ℝ) ^ k1) +
      (toReal (nsign right (nshr b k2)) -
        (if right then (1 : ℝ) else -1) * (toReal b / (2 : ℝ) ^ k2)) := by ring
  rw [h1]
  have hr2' : radReal 1 + radReal 1 = radReal 2 := by rw [← radReal_add]
  exact (abs_add_le _ _).trans (by linarith only [he1, he2, hr2'])

private lemma rh_c2_00_err (right : Bool) {a b : Nat}
    (ha : inRange a = true) (hb : inRange b = true) :
    |toReal (nadd (nshr a 2) (nsign right (nthreeEighths b))) -
      (toReal a / 4 + (if right then (1 : ℝ) else -1) * ((3 / 8 : ℝ) * toReal b))| ≤ radReal 3 := by
  have ⟨hra, hea⟩ := nshr_err 2 ha
  have ⟨hnb, heb⟩ := nthreeEighths_props hb
  have h2m : 2 * MAX_V ≤ BIAS := by norm_num [MAX_V, BIAS]
  have h3m : MAX_V + 2 * MAX_V ≤ BIAS := by norm_num [MAX_V, BIAS]
  have hnb_s : nabs (nsign right (nthreeEighths b)) ≤ 2 * MAX_V ∧
      toReal (nsign right (nthreeEighths b)) =
        (if right then (1 : ℝ) else -1) * toReal (nthreeEighths b) := by
    have ⟨_, _, _, _, _, _, _, _, _, h2b, _, _⟩ := const_le_bias
    have hle : nthreeEighths b ≤ TWO_BIAS := by
      by_cases hge : BIAS ≤ nthreeEighths b
      · rw [nabs_eq_sub_of_ge hge] at hnb; omega
      · omega
    cases right
    · simp only [nsign, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, by rw [nneg_toReal hle]; ring⟩
      have heq : radReal (nabs (nneg (nthreeEighths b))) = radReal (nabs (nthreeEighths b)) := by
        rw [nabs_toReal, nabs_toReal, nneg_toReal hle, abs_neg]
      have hne : nabs (nneg (nthreeEighths b)) = nabs (nthreeEighths b) := by
        unfold radReal at heq
        have hR : ((nabs (nneg (nthreeEighths b)) : ℕ) : ℝ) =
            ((nabs (nthreeEighths b) : ℕ) : ℝ) :=
          (div_left_inj₀ scale_ne_zero).mp heq
        exact_mod_cast hR
      omega
    · simp [nsign, hnb]
  have ⟨hsum, _⟩ := nadd_nabs_le (nabs_le_of_inRange hra) hnb_s.1 h3m
  rw [nadd_toReal hsum, hnb_s.2]
  have h1 : toReal (nshr a 2) + (if right then (1 : ℝ) else -1) * toReal (nthreeEighths b) -
      (toReal a / 4 + (if right then (1 : ℝ) else -1) * ((3 / 8 : ℝ) * toReal b)) =
      (toReal (nshr a 2) - toReal a / (2 : ℝ) ^ 2) +
      (if right then (1 : ℝ) else -1) * (toReal (nthreeEighths b) - (3 / 8 : ℝ) * toReal b) := by
    ring
  rw [h1]
  have habs : |(if right then (1 : ℝ) else -1)| = 1 := by cases right <;> norm_num
  have h2 := abs_add_le (toReal (nshr a 2) - toReal a / (2 : ℝ) ^ 2)
    ((if right then (1 : ℝ) else -1) * (toReal (nthreeEighths b) - (3 / 8 : ℝ) * toReal b))
  rw [abs_mul, habs, one_mul] at h2
  have hr3 : radReal 1 + radReal 2 = radReal 3 := by rw [← radReal_add]
  linarith only [h2, hea, heb, hr3]

private lemma rh_c1_0_err (right : Bool) {a b c : Nat}
    (ha : inRange a = true) (hb : inRange b = true) (hc : inRange c = true) :
    |toReal (nadd (nadd (nshr a 1) (nsign right (nshr b 1))) (nthreeEighths c)) -
      (toReal a / 2 + (if right then (1 : ℝ) else -1) * (toReal b / 2) +
        (3 / 8 : ℝ) * toReal c)| ≤ radReal 4 := by
  have ⟨hra, _⟩ := nshr_err 1 ha
  have ⟨hrb, _⟩ := nshr_err 1 hb
  have ⟨hrbs, _⟩ := nsign_props right hrb
  have ⟨hnc, hec⟩ := nthreeEighths_props hc
  have h2m : MAX_V + MAX_V ≤ BIAS := by norm_num [MAX_V, BIAS]
  have h4m : (MAX_V + MAX_V) + 2 * MAX_V ≤ BIAS := by norm_num [MAX_V, BIAS]
  have ⟨hs1, hn1⟩ := nadd_nabs_le (nabs_le_of_inRange hra) (nabs_le_of_inRange hrbs) h2m
  have ⟨hs2, _⟩ := nadd_nabs_le hn1 hnc h4m
  rw [nadd_toReal hs2]
  have he12 := rh_shr_add_sshr_err right 1 1 ha hb
  have h1 : toReal (nadd (nshr a 1) (nsign right (nshr b 1))) + toReal (nthreeEighths c) -
      (toReal a / 2 + (if right then (1 : ℝ) else -1) * (toReal b / 2) +
        (3 / 8 : ℝ) * toReal c) =
      (toReal (nadd (nshr a 1) (nsign right (nshr b 1))) -
        (toReal a / (2 : ℝ) ^ 1 + (if right then (1 : ℝ) else -1) * (toReal b / (2 : ℝ) ^ 1))) +
      (toReal (nthreeEighths c) - (3 / 8 : ℝ) * toReal c) := by ring
  rw [h1]
  have hr4 : radReal 2 + radReal 2 = radReal 4 := by rw [← radReal_add]
  exact (abs_add_le _ _).trans (by linarith only [he12, hec, hr4])

private lemma rh_c1_j_err (right : Bool) {a b c : Nat}
    (ha : inRange a = true) (hb : inRange b = true) (hc : inRange c = true) :
    |toReal (nadd (nadd a (nsign right (nshr b 1))) (nshr c 2)) -
      (toReal a + (if right then (1 : ℝ) else -1) * (toReal b / 2) + toReal c / 4)| ≤
      radReal 2 := by
  have ⟨hrb, _⟩ := nshr_err 1 hb
  have ⟨hrbs, _⟩ := nsign_props right hrb
  have ⟨hrc, hec⟩ := nshr_err 2 hc
  have h2m : MAX_V + MAX_V ≤ BIAS := by norm_num [MAX_V, BIAS]
  have h3m : (MAX_V + MAX_V) + MAX_V ≤ BIAS := by norm_num [MAX_V, BIAS]
  have ⟨hs1, hn1⟩ := nadd_nabs_le (nabs_le_of_inRange ha) (nabs_le_of_inRange hrbs) h2m
  have ⟨hs2, _⟩ := nadd_nabs_le hn1 (nabs_le_of_inRange hrc) h3m
  rw [nadd_toReal hs2]
  have he12 := rh_add_sshr_err right 1 ha hb
  have h1 : toReal (nadd a (nsign right (nshr b 1))) + toReal (nshr c 2) -
      (toReal a + (if right then (1 : ℝ) else -1) * (toReal b / 2) + toReal c / 4) =
      (toReal (nadd a (nsign right (nshr b 1))) -
        (toReal a + (if right then (1 : ℝ) else -1) * (toReal b / (2 : ℝ) ^ 1))) +
      (toReal (nshr c 2) - toReal c / (2 : ℝ) ^ 2) := by ring
  rw [h1]
  have hr2 : radReal 1 + radReal 1 = radReal 2 := by rw [← radReal_add]
  exact (abs_add_le _ _).trans (by linarith only [he12, hec, hr2])

private lemma rh_c0_err (right : Bool) {a b c d : Nat}
    (ha : inRange a = true) (hb : inRange b = true)
    (hc : inRange c = true) (hd : inRange d = true) :
    |toReal (nadd (nadd (nadd a (nsign right (nshr b 1))) (nshr c 2))
        (nsign right (nshr d 3))) -
      (toReal a + (if right then (1 : ℝ) else -1) * (toReal b / 2) + toReal c / 4 +
        (if right then (1 : ℝ) else -1) * (toReal d / 8))| ≤ radReal 3 := by
  have ⟨hrb, _⟩ := nshr_err 1 hb
  have ⟨hrbs, _⟩ := nsign_props right hrb
  have ⟨hrc, _⟩ := nshr_err 2 hc
  have ⟨hrd, _⟩ := nshr_err 3 hd
  have ⟨hrds, _⟩ := nsign_props right hrd
  have h2m : MAX_V + MAX_V ≤ BIAS := by norm_num [MAX_V, BIAS]
  have h3m : (MAX_V + MAX_V) + MAX_V ≤ BIAS := by norm_num [MAX_V, BIAS]
  have h4m : ((MAX_V + MAX_V) + MAX_V) + MAX_V ≤ BIAS := by norm_num [MAX_V, BIAS]
  have ⟨hs1, hn1⟩ := nadd_nabs_le (nabs_le_of_inRange ha) (nabs_le_of_inRange hrbs) h2m
  have ⟨hs2, hn2⟩ := nadd_nabs_le hn1 (nabs_le_of_inRange hrc) h3m
  have ⟨hs3, _⟩ := nadd_nabs_le hn2 (nabs_le_of_inRange hrds) h4m
  rw [nadd_toReal hs3]
  have he123 := rh_c1_j_err right ha hb hc
  have he4 := rh_sshr_err right 3 hd
  have h1 : toReal (nadd (nadd a (nsign right (nshr b 1))) (nshr c 2)) +
      toReal (nsign right (nshr d 3)) -
      (toReal a + (if right then (1 : ℝ) else -1) * (toReal b / 2) + toReal c / 4 +
        (if right then (1 : ℝ) else -1) * (toReal d / 8)) =
      (toReal (nadd (nadd a (nsign right (nshr b 1))) (nshr c 2)) -
        (toReal a + (if right then (1 : ℝ) else -1) * (toReal b / 2) + toReal c / 4)) +
      (toReal (nsign right (nshr d 3)) -
        (if right then (1 : ℝ) else -1) * (toReal d / (2 : ℝ) ^ 3)) := by ring
  rw [h1]
  have hr3 : radReal 2 + radReal 1 = radReal 3 := by rw [← radReal_add]
  exact (abs_add_le _ _).trans (by linarith only [he123, he4, hr3])

private lemma TM3_5.poly_restrictHalf0 (t : TM3_5) (right : Bool) (w : Fin 5 → ℝ) :
    t.evalPoly (halfSub 0 right w) =
    (toReal t.c0 +
      (if right then (1 : ℝ) else -1) * (toReal t.c1_0 / 2) +
      toReal t.c2_00 / 4 +
      (if right then (1 : ℝ) else -1) * (toReal t.c3_000 / 8)) +
    ((toReal t.c1_0 / 2 +
       (if right then (1 : ℝ) else -1) * (toReal t.c2_00 / 2) +
       (3 / 8 : ℝ) * toReal t.c3_000) * w 0 +
     (toReal t.c1_1 +
       (if right then (1 : ℝ) else -1) * (toReal t.c2_01 / 2) +
       toReal t.c3_001 / 4) * w 1 +
     (toReal t.c1_2 +
       (if right then (1 : ℝ) else -1) * (toReal t.c2_02 / 2) +
       toReal t.c3_002 / 4) * w 2 +
     (toReal t.c1_3 +
       (if right then (1 : ℝ) else -1) * (toReal t.c2_03 / 2) +
       toReal t.c3_003 / 4) * w 3 +
     (toReal t.c1_4 +
       (if right then (1 : ℝ) else -1) * (toReal t.c2_04 / 2) +
       toReal t.c3_004 / 4) * w 4) +
    ((toReal t.c2_00 / 4 +
       (if right then (1 : ℝ) else -1) * ((3 / 8 : ℝ) * toReal t.c3_000)) * (w 0 * w 0) +
     (toReal t.c2_01 / 2 +
       (if right then (1 : ℝ) else -1) * (toReal t.c3_001 / 2)) * (w 0 * w 1) +
     (toReal t.c2_02 / 2 +
       (if right then (1 : ℝ) else -1) * (toReal t.c3_002 / 2)) * (w 0 * w 2) +
     (toReal t.c2_03 / 2 +
       (if right then (1 : ℝ) else -1) * (toReal t.c3_003 / 2)) * (w 0 * w 3) +
     (toReal t.c2_04 / 2 +
       (if right then (1 : ℝ) else -1) * (toReal t.c3_004 / 2)) * (w 0 * w 4)) +
    ((toReal t.c2_11 +
       (if right then (1 : ℝ) else -1) * (toReal t.c3_011 / 2)) * (w 1 * w 1) +
     (toReal t.c2_12 +
       (if right then (1 : ℝ) else -1) * (toReal t.c3_012 / 2)) * (w 1 * w 2) +
     (toReal t.c2_13 +
       (if right then (1 : ℝ) else -1) * (toReal t.c3_013 / 2)) * (w 1 * w 3) +
     (toReal t.c2_14 +
       (if right then (1 : ℝ) else -1) * (toReal t.c3_014 / 2)) * (w 1 * w 4) +
     (toReal t.c2_22 +
       (if right then (1 : ℝ) else -1) * (toReal t.c3_022 / 2)) * (w 2 * w 2)) +
    ((toReal t.c2_23 +
       (if right then (1 : ℝ) else -1) * (toReal t.c3_023 / 2)) * (w 2 * w 3) +
     (toReal t.c2_24 +
       (if right then (1 : ℝ) else -1) * (toReal t.c3_024 / 2)) * (w 2 * w 4) +
     (toReal t.c2_33 +
       (if right then (1 : ℝ) else -1) * (toReal t.c3_033 / 2)) * (w 3 * w 3) +
     (toReal t.c2_34 +
       (if right then (1 : ℝ) else -1) * (toReal t.c3_034 / 2)) * (w 3 * w 4) +
     (toReal t.c2_44 +
       (if right then (1 : ℝ) else -1) * (toReal t.c3_044 / 2)) * (w 4 * w 4)) +
    ((toReal t.c3_000 / 8) * (w 0 * w 0 * w 0) +
     (toReal t.c3_001 / 4) * (w 0 * w 0 * w 1) +
     (toReal t.c3_002 / 4) * (w 0 * w 0 * w 2) +
     (toReal t.c3_003 / 4) * (w 0 * w 0 * w 3) +
     (toReal t.c3_004 / 4) * (w 0 * w 0 * w 4)) +
    ((toReal t.c3_011 / 2) * (w 0 * w 1 * w 1) +
     (toReal t.c3_012 / 2) * (w 0 * w 1 * w 2) +
     (toReal t.c3_013 / 2) * (w 0 * w 1 * w 3) +
     (toReal t.c3_014 / 2) * (w 0 * w 1 * w 4) +
     (toReal t.c3_022 / 2) * (w 0 * w 2 * w 2)) +
    ((toReal t.c3_023 / 2) * (w 0 * w 2 * w 3) +
     (toReal t.c3_024 / 2) * (w 0 * w 2 * w 4) +
     (toReal t.c3_033 / 2) * (w 0 * w 3 * w 3) +
     (toReal t.c3_034 / 2) * (w 0 * w 3 * w 4) +
     (toReal t.c3_044 / 2) * (w 0 * w 4 * w 4)) +
    ((toReal t.c3_111) * (w 1 * w 1 * w 1) +
     (toReal t.c3_112) * (w 1 * w 1 * w 2) +
     (toReal t.c3_113) * (w 1 * w 1 * w 3) +
     (toReal t.c3_114) * (w 1 * w 1 * w 4) +
     (toReal t.c3_122) * (w 1 * w 2 * w 2)) +
    ((toReal t.c3_123) * (w 1 * w 2 * w 3) +
     (toReal t.c3_124) * (w 1 * w 2 * w 4) +
     (toReal t.c3_133) * (w 1 * w 3 * w 3) +
     (toReal t.c3_134) * (w 1 * w 3 * w 4) +
     (toReal t.c3_144) * (w 1 * w 4 * w 4)) +
    ((toReal t.c3_222) * (w 2 * w 2 * w 2) +
     (toReal t.c3_223) * (w 2 * w 2 * w 3) +
     (toReal t.c3_224) * (w 2 * w 2 * w 4) +
     (toReal t.c3_233) * (w 2 * w 3 * w 3) +
     (toReal t.c3_234) * (w 2 * w 3 * w 4)) +
    ((toReal t.c3_244) * (w 2 * w 4 * w 4) +
     (toReal t.c3_333) * (w 3 * w 3 * w 3) +
     (toReal t.c3_334) * (w 3 * w 3 * w 4) +
     (toReal t.c3_344) * (w 3 * w 4 * w 4) +
     (toReal t.c3_444) * (w 4 * w 4 * w 4)) := by
  dsimp only [TM3_5.evalPoly, TM3_5.eval0, TM3_5.eval1, TM3_5.eval2, TM3_5.eval2_0,
    TM3_5.eval2_1, TM3_5.eval2_2, TM3_5.eval3, TM3_5.eval3_0, TM3_5.eval3_1, TM3_5.eval3_2,
    TM3_5.eval3_3, TM3_5.eval3_4, TM3_5.eval3_5, TM3_5.eval3_6, halfSub]
  cases right
  · simp only [Fin.isValue, Bool.false_eq_true, ↓reduceIte, Fin.reduceEq]; ring
  · simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]; ring

lemma TM3_5.restrictHalf0_sound {t : TM3_5} {f : (Fin 5 → ℝ) → ℝ} (right : Bool) (ht : t.Mem f) :
    (t.restrictHalf0 right).Mem (fun w => f (halfSub 0 right w)) := by
  unfold TM3_5.restrictHalf0
  by_cases h1 : t.ok = true
  · simp only [h1, ↓reduceIte]
    apply TM3_5.withCheck_mem
    intro _ _ w hz
    rcases ht h1 with ⟨ra, hra⟩
    rcases TM3_5.allInRange_split ra with ⟨ra0, ra1, ra2, ra3⟩
    rcases TM3_5.range1_unpack ra1 with ⟨a1_0, a1_1, a1_2, a1_3, a1_4⟩
    rcases TM3_5.range2_0_unpack ra2 with ⟨a2_0_0, a2_0_1, a2_0_2, a2_0_3, a2_0_4⟩
    rcases TM3_5.range2_1_unpack ra2 with ⟨a2_1_0, a2_1_1, a2_1_2, a2_1_3, a2_1_4⟩
    rcases TM3_5.range2_2_unpack ra2 with ⟨a2_2_0, a2_2_1, a2_2_2, a2_2_3, a2_2_4⟩
    rcases TM3_5.range3_0_unpack ra3 with ⟨a3_0_0, a3_0_1, a3_0_2, a3_0_3, a3_0_4⟩
    rcases TM3_5.range3_1_unpack ra3 with ⟨a3_1_0, a3_1_1, a3_1_2, a3_1_3, a3_1_4⟩
    rcases TM3_5.range3_2_unpack ra3 with ⟨a3_2_0, a3_2_1, a3_2_2, a3_2_3, a3_2_4⟩
    rcases TM3_5.range3_3_unpack ra3 with ⟨a3_3_0, a3_3_1, a3_3_2, a3_3_3, a3_3_4⟩
    rcases TM3_5.range3_4_unpack ra3 with ⟨a3_4_0, a3_4_1, a3_4_2, a3_4_3, a3_4_4⟩
    rcases TM3_5.range3_5_unpack ra3 with ⟨a3_5_0, a3_5_1, a3_5_2, a3_5_3, a3_5_4⟩
    rcases TM3_5.range3_6_unpack ra3 with ⟨a3_6_0, a3_6_1, a3_6_2, a3_6_3, a3_6_4⟩
    set p : TM3_5 := ⟨
      nadd (nadd (nadd (t.c0) (nsign right (nshr t.c1_0 1))) (nshr t.c2_00 2)) (nsign right
         (nshr t.c3_000 3)),
      nadd (nadd (nshr t.c1_0 1) (nsign right (nshr t.c2_00 1))) (nthreeEighths t.c3_000),
      nadd (nadd (t.c1_1) (nsign right (nshr t.c2_01 1))) (nshr t.c3_001 2),
      nadd (nadd (t.c1_2) (nsign right (nshr t.c2_02 1))) (nshr t.c3_002 2),
      nadd (nadd (t.c1_3) (nsign right (nshr t.c2_03 1))) (nshr t.c3_003 2),
      nadd (nadd (t.c1_4) (nsign right (nshr t.c2_04 1))) (nshr t.c3_004 2),
      nadd (nshr t.c2_00 2) (nsign right (nthreeEighths t.c3_000)),
      nadd (nshr t.c2_01 1) (nsign right (nshr t.c3_001 1)),
      nadd (nshr t.c2_02 1) (nsign right (nshr t.c3_002 1)),
      nadd (nshr t.c2_03 1) (nsign right (nshr t.c3_003 1)),
      nadd (nshr t.c2_04 1) (nsign right (nshr t.c3_004 1)),
      nadd (t.c2_11) (nsign right (nshr t.c3_011 1)),
      nadd (t.c2_12) (nsign right (nshr t.c3_012 1)),
      nadd (t.c2_13) (nsign right (nshr t.c3_013 1)),
      nadd (t.c2_14) (nsign right (nshr t.c3_014 1)),
      nadd (t.c2_22) (nsign right (nshr t.c3_022 1)),
      nadd (t.c2_23) (nsign right (nshr t.c3_023 1)),
      nadd (t.c2_24) (nsign right (nshr t.c3_024 1)),
      nadd (t.c2_33) (nsign right (nshr t.c3_033 1)),
      nadd (t.c2_34) (nsign right (nshr t.c3_034 1)),
      nadd (t.c2_44) (nsign right (nshr t.c3_044 1)),
      nshr t.c3_000 3,
      nshr t.c3_001 2,
      nshr t.c3_002 2,
      nshr t.c3_003 2,
      nshr t.c3_004 2,
      nshr t.c3_011 1,
      nshr t.c3_012 1,
      nshr t.c3_013 1,
      nshr t.c3_014 1,
      nshr t.c3_022 1,
      nshr t.c3_023 1,
      nshr t.c3_024 1,
      nshr t.c3_033 1,
      nshr t.c3_034 1,
      nshr t.c3_044 1,
      t.c3_111,
      t.c3_112,
      t.c3_113,
      t.c3_114,
      t.c3_122,
      t.c3_123,
      t.c3_124,
      t.c3_133,
      t.c3_134,
      t.c3_144,
      t.c3_222,
      t.c3_223,
      t.c3_224,
      t.c3_233,
      t.c3_234,
      t.c3_244,
      t.c3_333,
      t.c3_334,
      t.c3_344,
      t.c3_444,
      t.rad + 51, true⟩
    have hsub : ∀ i, |halfSub 0 right w i| ≤ 1 := by
      intro i; unfold halfSub; split_ifs
      · have hw0 := abs_le.mp (hz 0); rw [abs_le]
        exact ⟨by linarith only [hw0.1], by linarith only [hw0.2]⟩
      · have hw0 := abs_le.mp (hz 0); rw [abs_le]
        exact ⟨by linarith only [hw0.1], by linarith only [hw0.2]⟩
      · exact hz i
    have hfw := hra (halfSub 0 right w) hsub
    have he0 : |p.eval0 - (toReal t.c0 +
        (if right then (1 : ℝ) else -1) * (toReal t.c1_0 / 2) +
        toReal t.c2_00 / 4 +
        (if right then (1 : ℝ) else -1) * (toReal t.c3_000 / 8))| ≤
        radReal 3 := by
      dsimp only [p, TM3_5.eval0]; exact (rh_c0_err right ra0 a1_0 a2_0_0 a3_0_0)
    have he1 : |p.eval1 w - (
        (toReal t.c1_0 / 2 +
          (if right then (1 : ℝ) else -1) * (toReal t.c2_00 / 2) +
          (3 / 8 : ℝ) * toReal t.c3_000) * w 0 +
        (toReal t.c1_1 +
          (if right then (1 : ℝ) else -1) * (toReal t.c2_01 / 2) +
          toReal t.c3_001 / 4) * w 1 +
        (toReal t.c1_2 +
          (if right then (1 : ℝ) else -1) * (toReal t.c2_02 / 2) +
          toReal t.c3_002 / 4) * w 2 +
        (toReal t.c1_3 +
          (if right then (1 : ℝ) else -1) * (toReal t.c2_03 / 2) +
          toReal t.c3_003 / 4) * w 3 +
        (toReal t.c1_4 +
          (if right then (1 : ℝ) else -1) * (toReal t.c2_04 / 2) +
          toReal t.c3_004 / 4) * w 4)| ≤
        radReal 12 := by
      dsimp only [p, TM3_5.eval1]; exact chunk5_err_sum rfl
        (rh_c1_0_err right a1_0 a2_0_0 a3_0_0)
        (rh_c1_j_err right a1_1 a2_0_1 a3_0_1)
        (rh_c1_j_err right a1_2 a2_0_2 a3_0_2)
        (rh_c1_j_err right a1_3 a2_0_3 a3_0_3)
        (rh_c1_j_err right a1_4 a2_0_4 a3_0_4)
        (hz 0) (hz 1) (hz 2) (hz 3) (hz 4)
    have he2_0 : |p.eval2_0 w - (
        (toReal t.c2_00 / 4 +
          (if right then (1 : ℝ) else -1) * ((3 / 8 : ℝ) * toReal t.c3_000)) * (w 0 * w 0) +
        (toReal t.c2_01 / 2 +
          (if right then (1 : ℝ) else -1) * (toReal t.c3_001 / 2)) * (w 0 * w 1) +
        (toReal t.c2_02 / 2 +
          (if right then (1 : ℝ) else -1) * (toReal t.c3_002 / 2)) * (w 0 * w 2) +
        (toReal t.c2_03 / 2 +
          (if right then (1 : ℝ) else -1) * (toReal t.c3_003 / 2)) * (w 0 * w 3) +
        (toReal t.c2_04 / 2 +
          (if right then (1 : ℝ) else -1) * (toReal t.c3_004 / 2)) * (w 0 * w 4))| ≤
        radReal 11 := by
      dsimp only [p, TM3_5.eval2_0]; exact chunk5_err_sum rfl
        (rh_c2_00_err right a2_0_0 a3_0_0)
        (by simpa only [pow_one] using
          rh_shr_add_sshr_err right 1 1 a2_0_1 a3_0_1)
        (by simpa only [pow_one] using
          rh_shr_add_sshr_err right 1 1 a2_0_2 a3_0_2)
        (by simpa only [pow_one] using
          rh_shr_add_sshr_err right 1 1 a2_0_3 a3_0_3)
        (by simpa only [pow_one] using
          rh_shr_add_sshr_err right 1 1 a2_0_4 a3_0_4)
        (abs_mul2_one (hz 0) (hz 0)) (abs_mul2_one (hz 0) (hz 1))
        (abs_mul2_one (hz 0) (hz 2)) (abs_mul2_one (hz 0) (hz 3)) (abs_mul2_one (hz 0) (hz 4))
    have he2_1 : |p.eval2_1 w - (
        (toReal t.c2_11 +
          (if right then (1 : ℝ) else -1) * (toReal t.c3_011 / 2)) * (w 1 * w 1) +
        (toReal t.c2_12 +
          (if right then (1 : ℝ) else -1) * (toReal t.c3_012 / 2)) * (w 1 * w 2) +
        (toReal t.c2_13 +
          (if right then (1 : ℝ) else -1) * (toReal t.c3_013 / 2)) * (w 1 * w 3) +
        (toReal t.c2_14 +
          (if right then (1 : ℝ) else -1) * (toReal t.c3_014 / 2)) * (w 1 * w 4) +
        (toReal t.c2_22 +
          (if right then (1 : ℝ) else -1) * (toReal t.c3_022 / 2)) * (w 2 * w 2))| ≤
        radReal 5 := by
      dsimp only [p, TM3_5.eval2_1]; exact chunk5_err_sum rfl
        (by simpa only [pow_one] using
          rh_add_sshr_err right 1 a2_1_0 a3_1_0)
        (by simpa only [pow_one] using
          rh_add_sshr_err right 1 a2_1_1 a3_1_1)
        (by simpa only [pow_one] using
          rh_add_sshr_err right 1 a2_1_2 a3_1_2)
        (by simpa only [pow_one] using
          rh_add_sshr_err right 1 a2_1_3 a3_1_3)
        (by simpa only [pow_one] using
          rh_add_sshr_err right 1 a2_1_4 a3_1_4)
        (abs_mul2_one (hz 1) (hz 1)) (abs_mul2_one (hz 1) (hz 2))
        (abs_mul2_one (hz 1) (hz 3)) (abs_mul2_one (hz 1) (hz 4)) (abs_mul2_one (hz 2) (hz 2))
    have he2_2 : |p.eval2_2 w - (
        (toReal t.c2_23 +
          (if right then (1 : ℝ) else -1) * (toReal t.c3_023 / 2)) * (w 2 * w 3) +
        (toReal t.c2_24 +
          (if right then (1 : ℝ) else -1) * (toReal t.c3_024 / 2)) * (w 2 * w 4) +
        (toReal t.c2_33 +
          (if right then (1 : ℝ) else -1) * (toReal t.c3_033 / 2)) * (w 3 * w 3) +
        (toReal t.c2_34 +
          (if right then (1 : ℝ) else -1) * (toReal t.c3_034 / 2)) * (w 3 * w 4) +
        (toReal t.c2_44 +
          (if right then (1 : ℝ) else -1) * (toReal t.c3_044 / 2)) * (w 4 * w 4))| ≤
        radReal 5 := by
      dsimp only [p, TM3_5.eval2_2]; exact chunk5_err_sum rfl
        (by simpa only [pow_one] using
          rh_add_sshr_err right 1 a2_2_0 a3_2_0)
        (by simpa only [pow_one] using
          rh_add_sshr_err right 1 a2_2_1 a3_2_1)
        (by simpa only [pow_one] using
          rh_add_sshr_err right 1 a2_2_2 a3_2_2)
        (by simpa only [pow_one] using
          rh_add_sshr_err right 1 a2_2_3 a3_2_3)
        (by simpa only [pow_one] using
          rh_add_sshr_err right 1 a2_2_4 a3_2_4)
        (abs_mul2_one (hz 2) (hz 3)) (abs_mul2_one (hz 2) (hz 4))
        (abs_mul2_one (hz 3) (hz 3)) (abs_mul2_one (hz 3) (hz 4)) (abs_mul2_one (hz 4) (hz 4))
    have he3_0 : |p.eval3_0 w - (
        (toReal t.c3_000 / 8) * (w 0 * w 0 * w 0) +
        (toReal t.c3_001 / 4) * (w 0 * w 0 * w 1) +
        (toReal t.c3_002 / 4) * (w 0 * w 0 * w 2) +
        (toReal t.c3_003 / 4) * (w 0 * w 0 * w 3) +
        (toReal t.c3_004 / 4) * (w 0 * w 0 * w 4))| ≤
        radReal 5 := by
      dsimp only [p, TM3_5.eval3_0]; exact chunk5_err_sum rfl
        (by simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using rh_shr_err 3 a3_0_0)
        (by simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using rh_shr_err 2 a3_0_1)
        (by simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using rh_shr_err 2 a3_0_2)
        (by simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using rh_shr_err 2 a3_0_3)
        (by simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using rh_shr_err 2 a3_0_4)
        (abs_mul3_one (hz 0) (hz 0) (hz 0)) (abs_mul3_one (hz 0) (hz 0) (hz 1))
        (abs_mul3_one (hz 0) (hz 0) (hz 2)) (abs_mul3_one (hz 0) (hz 0) (hz 3))
        (abs_mul3_one (hz 0) (hz 0) (hz 4))
    have he3_1 : |p.eval3_1 w - (
        (toReal t.c3_011 / 2) * (w 0 * w 1 * w 1) +
        (toReal t.c3_012 / 2) * (w 0 * w 1 * w 2) +
        (toReal t.c3_013 / 2) * (w 0 * w 1 * w 3) +
        (toReal t.c3_014 / 2) * (w 0 * w 1 * w 4) +
        (toReal t.c3_022 / 2) * (w 0 * w 2 * w 2))| ≤
        radReal 5 := by
      dsimp only [p, TM3_5.eval3_1]; exact chunk5_err_sum rfl
        (by simpa only [pow_one] using rh_shr_err 1 a3_1_0)
        (by simpa only [pow_one] using rh_shr_err 1 a3_1_1)
        (by simpa only [pow_one] using rh_shr_err 1 a3_1_2)
        (by simpa only [pow_one] using rh_shr_err 1 a3_1_3)
        (by simpa only [pow_one] using rh_shr_err 1 a3_1_4)
        (abs_mul3_one (hz 0) (hz 1) (hz 1)) (abs_mul3_one (hz 0) (hz 1) (hz 2))
        (abs_mul3_one (hz 0) (hz 1) (hz 3)) (abs_mul3_one (hz 0) (hz 1) (hz 4))
        (abs_mul3_one (hz 0) (hz 2) (hz 2))
    have he3_2 : |p.eval3_2 w - (
        (toReal t.c3_023 / 2) * (w 0 * w 2 * w 3) +
        (toReal t.c3_024 / 2) * (w 0 * w 2 * w 4) +
        (toReal t.c3_033 / 2) * (w 0 * w 3 * w 3) +
        (toReal t.c3_034 / 2) * (w 0 * w 3 * w 4) +
        (toReal t.c3_044 / 2) * (w 0 * w 4 * w 4))| ≤
        radReal 5 := by
      dsimp only [p, TM3_5.eval3_2]; exact chunk5_err_sum rfl
        (by simpa only [pow_one] using rh_shr_err 1 a3_2_0)
        (by simpa only [pow_one] using rh_shr_err 1 a3_2_1)
        (by simpa only [pow_one] using rh_shr_err 1 a3_2_2)
        (by simpa only [pow_one] using rh_shr_err 1 a3_2_3)
        (by simpa only [pow_one] using rh_shr_err 1 a3_2_4)
        (abs_mul3_one (hz 0) (hz 2) (hz 3)) (abs_mul3_one (hz 0) (hz 2) (hz 4))
        (abs_mul3_one (hz 0) (hz 3) (hz 3)) (abs_mul3_one (hz 0) (hz 3) (hz 4))
        (abs_mul3_one (hz 0) (hz 4) (hz 4))
    have he3_3 : |p.eval3_3 w - (
        (toReal t.c3_111) * (w 1 * w 1 * w 1) +
        (toReal t.c3_112) * (w 1 * w 1 * w 2) +
        (toReal t.c3_113) * (w 1 * w 1 * w 3) +
        (toReal t.c3_114) * (w 1 * w 1 * w 4) +
        (toReal t.c3_122) * (w 1 * w 2 * w 2))| ≤
        radReal 0 := by
      dsimp only [p, TM3_5.eval3_3]; exact chunk5_err_sum rfl
        (by rw [sub_self, abs_zero]; exact radReal_nonneg 0)
        (by rw [sub_self, abs_zero]; exact radReal_nonneg 0)
        (by rw [sub_self, abs_zero]; exact radReal_nonneg 0)
        (by rw [sub_self, abs_zero]; exact radReal_nonneg 0)
        (by rw [sub_self, abs_zero]; exact radReal_nonneg 0)
        (abs_mul3_one (hz 1) (hz 1) (hz 1)) (abs_mul3_one (hz 1) (hz 1) (hz 2))
        (abs_mul3_one (hz 1) (hz 1) (hz 3)) (abs_mul3_one (hz 1) (hz 1) (hz 4))
        (abs_mul3_one (hz 1) (hz 2) (hz 2))
    have he3_4 : |p.eval3_4 w - (
        (toReal t.c3_123) * (w 1 * w 2 * w 3) +
        (toReal t.c3_124) * (w 1 * w 2 * w 4) +
        (toReal t.c3_133) * (w 1 * w 3 * w 3) +
        (toReal t.c3_134) * (w 1 * w 3 * w 4) +
        (toReal t.c3_144) * (w 1 * w 4 * w 4))| ≤
        radReal 0 := by
      dsimp only [p, TM3_5.eval3_4]; exact chunk5_err_sum rfl
        (by rw [sub_self, abs_zero]; exact radReal_nonneg 0)
        (by rw [sub_self, abs_zero]; exact radReal_nonneg 0)
        (by rw [sub_self, abs_zero]; exact radReal_nonneg 0)
        (by rw [sub_self, abs_zero]; exact radReal_nonneg 0)
        (by rw [sub_self, abs_zero]; exact radReal_nonneg 0)
        (abs_mul3_one (hz 1) (hz 2) (hz 3)) (abs_mul3_one (hz 1) (hz 2) (hz 4))
        (abs_mul3_one (hz 1) (hz 3) (hz 3)) (abs_mul3_one (hz 1) (hz 3) (hz 4))
        (abs_mul3_one (hz 1) (hz 4) (hz 4))
    have he3_5 : |p.eval3_5 w - (
        (toReal t.c3_222) * (w 2 * w 2 * w 2) +
        (toReal t.c3_223) * (w 2 * w 2 * w 3) +
        (toReal t.c3_224) * (w 2 * w 2 * w 4) +
        (toReal t.c3_233) * (w 2 * w 3 * w 3) +
        (toReal t.c3_234) * (w 2 * w 3 * w 4))| ≤
        radReal 0 := by
      dsimp only [p, TM3_5.eval3_5]; exact chunk5_err_sum rfl
        (by rw [sub_self, abs_zero]; exact radReal_nonneg 0)
        (by rw [sub_self, abs_zero]; exact radReal_nonneg 0)
        (by rw [sub_self, abs_zero]; exact radReal_nonneg 0)
        (by rw [sub_self, abs_zero]; exact radReal_nonneg 0)
        (by rw [sub_self, abs_zero]; exact radReal_nonneg 0)
        (abs_mul3_one (hz 2) (hz 2) (hz 2)) (abs_mul3_one (hz 2) (hz 2) (hz 3))
        (abs_mul3_one (hz 2) (hz 2) (hz 4)) (abs_mul3_one (hz 2) (hz 3) (hz 3))
        (abs_mul3_one (hz 2) (hz 3) (hz 4))
    have he3_6 : |p.eval3_6 w - (
        (toReal t.c3_244) * (w 2 * w 4 * w 4) +
        (toReal t.c3_333) * (w 3 * w 3 * w 3) +
        (toReal t.c3_334) * (w 3 * w 3 * w 4) +
        (toReal t.c3_344) * (w 3 * w 4 * w 4) +
        (toReal t.c3_444) * (w 4 * w 4 * w 4))| ≤
        radReal 0 := by
      dsimp only [p, TM3_5.eval3_6]; exact chunk5_err_sum rfl
        (by rw [sub_self, abs_zero]; exact radReal_nonneg 0)
        (by rw [sub_self, abs_zero]; exact radReal_nonneg 0)
        (by rw [sub_self, abs_zero]; exact radReal_nonneg 0)
        (by rw [sub_self, abs_zero]; exact radReal_nonneg 0)
        (by rw [sub_self, abs_zero]; exact radReal_nonneg 0)
        (abs_mul3_one (hz 2) (hz 4) (hz 4)) (abs_mul3_one (hz 3) (hz 3) (hz 3))
        (abs_mul3_one (hz 3) (hz 3) (hz 4)) (abs_mul3_one (hz 3) (hz 4) (hz 4))
        (abs_mul3_one (hz 4) (hz 4) (hz 4))
    have h51 : radReal 3 + radReal 12 + radReal 11 + radReal 5 + radReal 5 + radReal 5 +
        radReal 5 + radReal 5 + radReal 0 + radReal 0 + radReal 0 + radReal 0 = radReal 51 := by
      simp only [← radReal_add]
    have hpoly_err : |t.evalPoly (halfSub 0 right w) - p.evalPoly w| ≤ radReal 51 := by
      rw [TM3_5.poly_restrictHalf0]
      set u0 := toReal t.c0 +
        (if right then (1 : ℝ) else -1) * (toReal t.c1_0 / 2) +
        toReal t.c2_00 / 4 +
        (if right then (1 : ℝ) else -1) * (toReal t.c3_000 / 8)
      set u1 :=
        (toReal t.c1_0 / 2 +
          (if right then (1 : ℝ) else -1) * (toReal t.c2_00 / 2) +
          (3 / 8 : ℝ) * toReal t.c3_000) * w 0 +
        (toReal t.c1_1 +
          (if right then (1 : ℝ) else -1) * (toReal t.c2_01 / 2) +
          toReal t.c3_001 / 4) * w 1 +
        (toReal t.c1_2 +
          (if right then (1 : ℝ) else -1) * (toReal t.c2_02 / 2) +
          toReal t.c3_002 / 4) * w 2 +
        (toReal t.c1_3 +
          (if right then (1 : ℝ) else -1) * (toReal t.c2_03 / 2) +
          toReal t.c3_003 / 4) * w 3 +
        (toReal t.c1_4 +
          (if right then (1 : ℝ) else -1) * (toReal t.c2_04 / 2) +
          toReal t.c3_004 / 4) * w 4
      set u2_0 :=
        (toReal t.c2_00 / 4 +
          (if right then (1 : ℝ) else -1) * ((3 / 8 : ℝ) * toReal t.c3_000)) * (w 0 * w 0) +
        (toReal t.c2_01 / 2 +
          (if right then (1 : ℝ) else -1) * (toReal t.c3_001 / 2)) * (w 0 * w 1) +
        (toReal t.c2_02 / 2 +
          (if right then (1 : ℝ) else -1) * (toReal t.c3_002 / 2)) * (w 0 * w 2) +
        (toReal t.c2_03 / 2 +
          (if right then (1 : ℝ) else -1) * (toReal t.c3_003 / 2)) * (w 0 * w 3) +
        (toReal t.c2_04 / 2 +
          (if right then (1 : ℝ) else -1) * (toReal t.c3_004 / 2)) * (w 0 * w 4)
      set u2_1 :=
        (toReal t.c2_11 +
          (if right then (1 : ℝ) else -1) * (toReal t.c3_011 / 2)) * (w 1 * w 1) +
        (toReal t.c2_12 +
          (if right then (1 : ℝ) else -1) * (toReal t.c3_012 / 2)) * (w 1 * w 2) +
        (toReal t.c2_13 +
          (if right then (1 : ℝ) else -1) * (toReal t.c3_013 / 2)) * (w 1 * w 3) +
        (toReal t.c2_14 +
          (if right then (1 : ℝ) else -1) * (toReal t.c3_014 / 2)) * (w 1 * w 4) +
        (toReal t.c2_22 +
          (if right then (1 : ℝ) else -1) * (toReal t.c3_022 / 2)) * (w 2 * w 2)
      set u2_2 :=
        (toReal t.c2_23 +
          (if right then (1 : ℝ) else -1) * (toReal t.c3_023 / 2)) * (w 2 * w 3) +
        (toReal t.c2_24 +
          (if right then (1 : ℝ) else -1) * (toReal t.c3_024 / 2)) * (w 2 * w 4) +
        (toReal t.c2_33 +
          (if right then (1 : ℝ) else -1) * (toReal t.c3_033 / 2)) * (w 3 * w 3) +
        (toReal t.c2_34 +
          (if right then (1 : ℝ) else -1) * (toReal t.c3_034 / 2)) * (w 3 * w 4) +
        (toReal t.c2_44 +
          (if right then (1 : ℝ) else -1) * (toReal t.c3_044 / 2)) * (w 4 * w 4)
      set u3_0 :=
        (toReal t.c3_000 / 8) * (w 0 * w 0 * w 0) +
        (toReal t.c3_001 / 4) * (w 0 * w 0 * w 1) +
        (toReal t.c3_002 / 4) * (w 0 * w 0 * w 2) +
        (toReal t.c3_003 / 4) * (w 0 * w 0 * w 3) +
        (toReal t.c3_004 / 4) * (w 0 * w 0 * w 4)
      set u3_1 :=
        (toReal t.c3_011 / 2) * (w 0 * w 1 * w 1) +
        (toReal t.c3_012 / 2) * (w 0 * w 1 * w 2) +
        (toReal t.c3_013 / 2) * (w 0 * w 1 * w 3) +
        (toReal t.c3_014 / 2) * (w 0 * w 1 * w 4) +
        (toReal t.c3_022 / 2) * (w 0 * w 2 * w 2)
      set u3_2 :=
        (toReal t.c3_023 / 2) * (w 0 * w 2 * w 3) +
        (toReal t.c3_024 / 2) * (w 0 * w 2 * w 4) +
        (toReal t.c3_033 / 2) * (w 0 * w 3 * w 3) +
        (toReal t.c3_034 / 2) * (w 0 * w 3 * w 4) +
        (toReal t.c3_044 / 2) * (w 0 * w 4 * w 4)
      set u3_3 :=
        (toReal t.c3_111) * (w 1 * w 1 * w 1) +
        (toReal t.c3_112) * (w 1 * w 1 * w 2) +
        (toReal t.c3_113) * (w 1 * w 1 * w 3) +
        (toReal t.c3_114) * (w 1 * w 1 * w 4) +
        (toReal t.c3_122) * (w 1 * w 2 * w 2)
      set u3_4 :=
        (toReal t.c3_123) * (w 1 * w 2 * w 3) +
        (toReal t.c3_124) * (w 1 * w 2 * w 4) +
        (toReal t.c3_133) * (w 1 * w 3 * w 3) +
        (toReal t.c3_134) * (w 1 * w 3 * w 4) +
        (toReal t.c3_144) * (w 1 * w 4 * w 4)
      set u3_5 :=
        (toReal t.c3_222) * (w 2 * w 2 * w 2) +
        (toReal t.c3_223) * (w 2 * w 2 * w 3) +
        (toReal t.c3_224) * (w 2 * w 2 * w 4) +
        (toReal t.c3_233) * (w 2 * w 3 * w 3) +
        (toReal t.c3_234) * (w 2 * w 3 * w 4)
      set u3_6 :=
        (toReal t.c3_244) * (w 2 * w 4 * w 4) +
        (toReal t.c3_333) * (w 3 * w 3 * w 3) +
        (toReal t.c3_334) * (w 3 * w 3 * w 4) +
        (toReal t.c3_344) * (w 3 * w 4 * w 4) +
        (toReal t.c3_444) * (w 4 * w 4 * w 4)
      have hsp : (u0 + u1 + u2_0 + u2_1 + u2_2 + u3_0 + u3_1 + u3_2 + u3_3 +
          u3_4 + u3_5 + u3_6) - p.evalPoly w =
          ((u0 - p.eval0) + (u1 - p.eval1 w) + (u2_0 - p.eval2_0 w) +
           (u2_1 - p.eval2_1 w) + (u2_2 - p.eval2_2 w)) +
          ((u3_0 - p.eval3_0 w) + (u3_1 - p.eval3_1 w) + (u3_2 - p.eval3_2 w) +
           (u3_3 - p.eval3_3 w) + (u3_4 - p.eval3_4 w) + (u3_5 - p.eval3_5 w) +
           (u3_6 - p.eval3_6 w)) := by dsimp only [TM3_5.evalPoly, TM3_5.eval2, TM3_5.eval3]; ring
      rw [hsp]
      have s0 := abs_add_le ((u0 - p.eval0) + (u1 - p.eval1 w) + (u2_0 - p.eval2_0 w) +
        (u2_1 - p.eval2_1 w) + (u2_2 - p.eval2_2 w))
        ((u3_0 - p.eval3_0 w) + (u3_1 - p.eval3_1 w) + (u3_2 - p.eval3_2 w) +
         (u3_3 - p.eval3_3 w) + (u3_4 - p.eval3_4 w) + (u3_5 - p.eval3_5 w) +
         (u3_6 - p.eval3_6 w))
      have s1 := abs_sum5_le (u0 - p.eval0) (u1 - p.eval1 w) (u2_0 - p.eval2_0 w)
        (u2_1 - p.eval2_1 w) (u2_2 - p.eval2_2 w)
      have s2 := abs_sum7_le (u3_0 - p.eval3_0 w) (u3_1 - p.eval3_1 w) (u3_2 - p.eval3_2 w)
        (u3_3 - p.eval3_3 w) (u3_4 - p.eval3_4 w) (u3_5 - p.eval3_5 w) (u3_6 - p.eval3_6 w)
      rw [abs_sub_comm u0, abs_sub_comm u1, abs_sub_comm u2_0, abs_sub_comm u2_1,
        abs_sub_comm u2_2] at s1
      rw [abs_sub_comm u3_0, abs_sub_comm u3_1, abs_sub_comm u3_2, abs_sub_comm u3_3,
        abs_sub_comm u3_4, abs_sub_comm u3_5, abs_sub_comm u3_6] at s2
      linarith only [s0, s1, s2, he0, he1, he2_0, he2_1, he2_2,
        he3_0, he3_1, he3_2, he3_3, he3_4, he3_5, he3_6, h51]
    change |f (halfSub 0 right w) - p.evalPoly w| ≤ radReal (t.rad + 51)
    rw [radReal_add]
    have htri : |f (halfSub 0 right w) - p.evalPoly w| ≤
        |f (halfSub 0 right w) - t.evalPoly (halfSub 0 right w)| +
        |t.evalPoly (halfSub 0 right w) - p.evalPoly w| := by
      have : f (halfSub 0 right w) - p.evalPoly w =
          (f (halfSub 0 right w) - t.evalPoly (halfSub 0 right w)) +
          (t.evalPoly (halfSub 0 right w) - p.evalPoly w) := by ring
      rw [this]; exact abs_add_le _ _
    linarith only [htri, hfw, hpoly_err]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    exact TM3_5.top_sound _

theorem TM3_5.restrictHalf_sound {t : TM3_5} {f : (Fin 5 → ℝ) → ℝ}
    (ax : Fin 5) (right : Bool) (ht : t.Mem f) :
    (t.restrictHalf ax right).Mem (fun w => f (halfSub ax right w)) := by
  have h1 := TM3_5.swapAxis_sound ax ht
  have h2 := TM3_5.restrictHalf0_sound right h1
  have h3 := TM3_5.swapAxis_sound ax h2
  have hfun : (fun w => f (fun i =>
      halfSub 0 right (fun j => w (Equiv.swap (0 : Fin 5) ax j))
        (Equiv.swap (0 : Fin 5) ax i))) =
      fun w => f (halfSub ax right w) := by
    funext w; congr 1; funext i
    unfold halfSub
    by_cases hi : i = ax
    · subst hi
      simp [Equiv.swap_apply_right]
    · have hne : Equiv.swap (0 : Fin 5) ax i ≠ 0 := by
        intro h0
        apply hi
        have := congrArg (Equiv.swap (0 : Fin 5) ax) h0
        simpa using this
      simp [hi, hne]
  simpa only [TM3_5.restrictHalf, hfun] using h3

/-! ### 5. Five-Dimensional Dyadic Boxes, Face-Dropping Cut, and Abstract B&B Tree Verifier -/

/-- Exact face-dropping upper bound (`N_clean` lemma): dropping any subset of nonnegative faces
yields a valid upper bound `tetScore a b c d ≤ tetDet a b c d ^ 2 / N_sub ^ 3`. -/
theorem tetScore_le_div_subArea_cube {a b c d : Vec3} {N_sub : ℝ}
    (hpos : 0 < N_sub) (hle : N_sub ≤ tetDoubleArea a b c d) :
    tetScore a b c d ≤ tetDet a b c d ^ 2 / N_sub ^ 3 := by
  unfold tetScore
  exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hpos 3)
    (pow_le_pow_left₀ hpos.le hle 3)

/-- Five-dimensional axis-aligned box represented by offset-binary endpoints `[lo, hi]`. -/
structure Box5 where
  lo0 : Nat
  hi0 : Nat
  lo1 : Nat
  hi1 : Nat
  lo2 : Nat
  hi2 : Nat
  lo3 : Nat
  hi3 : Nat
  lo4 : Nat
  hi4 : Nat
  deriving Repr, DecidableEq

/-- Coordinate lower/upper endpoint accessors for `Box5`. -/
@[inline] def Box5.lo (B : Box5) (i : Fin 5) : Nat :=
  match i with
  | ⟨0, _⟩ => B.lo0
  | ⟨1, _⟩ => B.lo1
  | ⟨2, _⟩ => B.lo2
  | ⟨3, _⟩ => B.lo3
  | ⟨4, _⟩ => B.lo4

@[inline] def Box5.hi (B : Box5) (i : Fin 5) : Nat :=
  match i with
  | ⟨0, _⟩ => B.hi0
  | ⟨1, _⟩ => B.hi1
  | ⟨2, _⟩ => B.hi2
  | ⟨3, _⟩ => B.hi3
  | ⟨4, _⟩ => B.hi4

/-- Point membership in a 5D box `B`. -/
def Box5.Mem (B : Box5) (x : Fin 5 → ℝ) : Prop :=
  ∀ i : Fin 5, toReal (B.lo i) ≤ x i ∧ x i ≤ toReal (B.hi i)

/-- Exact split of `Box5` along axis `ax : Fin 5` at coordinate `mid`. -/
@[inline] def Box5.splitAt (B : Box5) (ax : Fin 5) (mid : Nat) : Box5 × Box5 :=
  match ax with
  | ⟨0, _⟩ => ({ B with hi0 := mid }, { B with lo0 := mid })
  | ⟨1, _⟩ => ({ B with hi1 := mid }, { B with lo1 := mid })
  | ⟨2, _⟩ => ({ B with hi2 := mid }, { B with lo2 := mid })
  | ⟨3, _⟩ => ({ B with hi3 := mid }, { B with lo3 := mid })
  | ⟨4, _⟩ => ({ B with hi4 := mid }, { B with lo4 := mid })

/-- Midpoint split `mid = (lo + hi) >>> 1`. -/
@[inline] def Box5.splitHalf (B : Box5) (ax : Fin 5) : Box5 × Box5 :=
  B.splitAt ax ((B.lo ax + B.hi ax) >>> 1)

lemma Box5.mem_splitAt (B : Box5) (ax : Fin 5) (mid : Nat) {x : Fin 5 → ℝ} (hx : B.Mem x) :
    (B.splitAt ax mid).1.Mem x ∨ (B.splitAt ax mid).2.Mem x := by
  have hlo1 : ∀ i, (B.splitAt ax mid).1.lo i = B.lo i := by
    intro i; fin_cases ax <;> fin_cases i <;> rfl
  have hhi1 : ∀ i, (B.splitAt ax mid).1.hi i = if i = ax then mid else B.hi i := by
    intro i; fin_cases ax <;> fin_cases i <;> rfl
  have hlo2 : ∀ i, (B.splitAt ax mid).2.lo i = if i = ax then mid else B.lo i := by
    intro i; fin_cases ax <;> fin_cases i <;> rfl
  have hhi2 : ∀ i, (B.splitAt ax mid).2.hi i = B.hi i := by
    intro i; fin_cases ax <;> fin_cases i <;> rfl
  by_cases hle : x ax ≤ toReal mid
  · left; intro i; rw [hlo1, hhi1]; split_ifs with h
    · subst h; exact ⟨(hx i).1, hle⟩
    · exact hx i
  · right; have hge : toReal mid ≤ x ax := le_of_not_ge hle
    intro i; rw [hlo2, hhi2]; split_ifs with h
    · subst h; exact ⟨hge, (hx i).2⟩
    · exact hx i

/-- Exact affine map from `[-1, 1]^5` onto `Box5`: `x_i(z) = mid_i + halfW_i * z_i`. -/
noncomputable def Box5.affineMap (B : Box5) (z : Fin 5 → ℝ) : Fin 5 → ℝ :=
  fun i => (toReal (B.lo i) + toReal (B.hi i)) / 2 +
    ((toReal (B.hi i) - toReal (B.lo i)) / 2) * z i

lemma Box5.exists_affine_preimage {B : Box5} {x : Fin 5 → ℝ} (hx : B.Mem x) :
    ∃ z : Fin 5 → ℝ, (∀ i, |z i| ≤ 1) ∧ B.affineMap z = x := by
  let z : Fin 5 → ℝ := fun i =>
    if toReal (B.hi i) = toReal (B.lo i) then 0
    else (2 * x i - (toReal (B.lo i) + toReal (B.hi i))) / (toReal (B.hi i) - toReal (B.lo i))
  refine ⟨z, fun i => ?_, funext fun i => ?_⟩
  · dsimp only [z]
    split_ifs with heq
    · norm_num
    · have ⟨hlo, hhi⟩ := hx i
      have hpos : 0 < toReal (B.hi i) - toReal (B.lo i) :=
        lt_of_le_of_ne (by linarith only [hlo, hhi]) (Ne.symm (sub_ne_zero.mpr heq))
      rw [abs_le]
      constructor
      · rw [le_div_iff₀ hpos]; linarith only [hlo]
      · rw [div_le_iff₀ hpos]; linarith only [hhi]
  · dsimp only [Box5.affineMap, z]
    split_ifs with heq
    · have ⟨hlo, hhi⟩ := hx i; linarith only [hlo, hhi, heq]
    · have hne : toReal (B.hi i) - toReal (B.lo i) ≠ 0 := sub_ne_zero.mpr heq
      field_simp [hne]; ring

/-- Coordinate `TM2_5` enclosing `z ↦ (B.affineMap z) i` when `B.lo i + B.hi i` is even. -/
@[inline] def Box5.coordTM2 (B : Box5) (i : Fin 5) : TM2_5 :=
  let lo := B.lo i
  let hi := B.hi i
  if lo.ble hi && ((lo + hi) % 2).beq 0 then
    let m := (lo + hi) >>> 1
    let hw := BIAS + ((hi - lo) >>> 1)
    TM2_5.var i m hw
  else TM2_5.top

/-- Coordinate `TM3_5` enclosing `z ↦ (B.affineMap z) i` when `B.lo i + B.hi i` is even. -/
@[inline] def Box5.coordTM3 (B : Box5) (i : Fin 5) : TM3_5 :=
  let lo := B.lo i
  let hi := B.hi i
  if lo.ble hi && ((lo + hi) % 2).beq 0 then
    let m := (lo + hi) >>> 1
    let hw := BIAS + ((hi - lo) >>> 1)
    TM3_5.var i m hw
  else TM3_5.top

private lemma box_even_mid_hw {lo hi : Nat} (hle : lo ≤ hi) (heven : (lo + hi) % 2 = 0) :
    toReal ((lo + hi) >>> 1) = (toReal lo + toReal hi) / 2 ∧
    toReal (BIAS + ((hi - lo) >>> 1)) = (toReal hi - toReal lo) / 2 := by
  have hm : (lo + hi) >>> 1 = (lo + hi) / 2 := Nat.shiftRight_eq_div_pow _ 1
  have hh : (hi - lo) >>> 1 = (hi - lo) / 2 := Nat.shiftRight_eq_div_pow _ 1
  rw [hm, hh]
  have h2m : 2 * ((lo + hi) / 2) = lo + hi := by omega
  have h2h : 2 * ((hi - lo) / 2) = hi - lo := by omega
  have hR1 : (2 : ℝ) * (((lo + hi) / 2 : ℕ) : ℝ) = (lo : ℝ) + (hi : ℝ) := by exact_mod_cast h2m
  have hR2 : (2 : ℝ) * (((hi - lo) / 2 : ℕ) : ℝ) = (hi : ℝ) - (lo : ℝ) := by
    have hnat : 2 * ((hi - lo) / 2) + lo = hi := by omega
    have hR : (2 : ℝ) * (((hi - lo) / 2 : ℕ) : ℝ) + (lo : ℝ) = (hi : ℝ) := by exact_mod_cast hnat
    linarith only [hR]
  constructor
  · unfold toReal; field_simp [scale_ne_zero]; linarith only [hR1]
  · rw [toReal_bias_add]; unfold radReal toReal; field_simp [scale_ne_zero]; linarith only [hR2]

lemma Box5.coordTM2_sound (B : Box5) (i : Fin 5) :
    (B.coordTM2 i).Mem (fun z => B.affineMap z i) := by
  intro hok
  unfold Box5.coordTM2 at hok ⊢
  by_cases h1 : ((B.lo i).ble (B.hi i) && ((B.lo i + B.hi i) % 2).beq 0) = true
  · simp only [h1, ↓reduceIte] at hok ⊢
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h1
    have ⟨hm, hh⟩ := box_even_mid_hw h1.1 h1.2
    have hv := TM2_5.var_sound i ((B.lo i + B.hi i) >>> 1) (BIAS + ((B.hi i - B.lo i) >>> 1)) hok
    refine ⟨hv.1, fun z hz => ?_⟩
    unfold Box5.affineMap
    rw [← hm, ← hh]
    exact hv.2 z hz
  · simp [h1, TM2_5.top] at hok

lemma Box5.coordTM3_sound (B : Box5) (i : Fin 5) :
    (B.coordTM3 i).Mem (fun z => B.affineMap z i) := by
  intro hok
  unfold Box5.coordTM3 at hok ⊢
  by_cases h1 : ((B.lo i).ble (B.hi i) && ((B.lo i + B.hi i) % 2).beq 0) = true
  · simp only [h1, ↓reduceIte] at hok ⊢
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h1
    have ⟨hm, hh⟩ := box_even_mid_hw h1.1 h1.2
    have hv := TM3_5.var_sound i ((B.lo i + B.hi i) >>> 1) (BIAS + ((B.hi i - B.lo i) >>> 1)) hok
    refine ⟨hv.1, fun z hz => ?_⟩
    unfold Box5.affineMap
    rw [← hm, ← hh]
    exact hv.2 z hz
  · simp [h1, TM3_5.top] at hok

/-- Zero-multiplication polynomial-reuse certificate subtree for an inherited `TM3_5`. -/
inductive PolyReuseTree where
  | leaf : PolyReuseTree
  | split (ax : Fin 5) (left right : PolyReuseTree) : PolyReuseTree
  deriving Repr, DecidableEq

/-- Verify positivity of a `TM3_5` over `[-1, 1]^5` by recursive `restrictHalf` splitting. -/
def verifyReuseTM3 (t : TM3_5) : PolyReuseTree → Bool
  | .leaf => t.isPos
  | .split ax l r =>
      verifyReuseTM3 (t.restrictHalf ax false) l &&
      verifyReuseTM3 (t.restrictHalf ax true) r

theorem verifyReuseTM3_sound (tree : PolyReuseTree) :
    ∀ {t : TM3_5} {f : (Fin 5 → ℝ) → ℝ}, t.Mem f → verifyReuseTM3 t tree = true →
      ∀ z : Fin 5 → ℝ, (∀ i, |z i| ≤ 1) → 0 < f z := by
  induction tree with
  | leaf =>
    intro t f ht hok z hz
    exact TM3_5.isPos_sound ht hok hz
  | split ax l r ihl ihr =>
    intro t f ht hok z hz
    simp only [verifyReuseTM3, Bool.and_eq_true] at hok
    by_cases hneg : z ax ≤ 0
    · let w : Fin 5 → ℝ := fun i => if i = ax then 2 * z ax + 1 else z i
      have hw : ∀ i, |w i| ≤ 1 := by
        intro i; dsimp only [w]; split_ifs
        · have hzax := abs_le.mp (hz ax); rw [abs_le]
          exact ⟨by linarith only [hzax.1], by linarith only [hneg]⟩
        · exact hz i
      have hsub : halfSub ax false w = z := by
        funext i; unfold halfSub; dsimp only [w]
        by_cases hi : i = ax <;> simp [hi]
      have hpos := ihl (TM3_5.restrictHalf_sound ax false ht) hok.1 w hw
      simpa only [hsub] using hpos
    · have hpos_ax : 0 ≤ z ax := le_of_not_ge hneg
      let w : Fin 5 → ℝ := fun i => if i = ax then 2 * z ax - 1 else z i
      have hw : ∀ i, |w i| ≤ 1 := by
        intro i; dsimp only [w]; split_ifs
        · have hzax := abs_le.mp (hz ax); rw [abs_le]
          exact ⟨by linarith only [hpos_ax], by linarith only [hzax.2]⟩
        · exact hz i
      have hsub : halfSub ax true w = z := by
        funext i; unfold halfSub; dsimp only [w]
        by_cases hi : i = ax <;> simp [hi]
      have hpos := ihr (TM3_5.restrictHalf_sound ax true ht) hok.2 w hw
      simpa only [hsub] using hpos

/-- Abstract 5D branch-and-bound certificate tree supporting midpoint splits, arbitrary
aligned splits (e.g. `3/8`-grid alignment), tagged leaves, and zero-mul `PolyReuseTree` subtrees. -/
inductive CertTree where
  | leaf (tag : Nat) : CertTree
  | reuse (sub : PolyReuseTree) : CertTree
  | splitHalf (ax : Fin 5) (left right : CertTree) : CertTree
  | splitAt (ax : Fin 5) (mid : Nat) (left right : CertTree) : CertTree
  deriving Repr, DecidableEq

/-- Abstract certificate verifier parameterized by a leaf checker and a `TM3_5` builder. -/
def verifyCertTree (checkLeaf : Nat → Box5 → Bool) (buildTM3 : Box5 → TM3_5)
    (B : Box5) : CertTree → Bool
  | .leaf tag => checkLeaf tag B
  | .reuse sub => verifyReuseTM3 (buildTM3 B) sub
  | .splitHalf ax l r =>
      let (bl, br) := B.splitHalf ax
      verifyCertTree checkLeaf buildTM3 bl l && verifyCertTree checkLeaf buildTM3 br r
  | .splitAt ax mid l r =>
      let (bl, br) := B.splitAt ax mid
      verifyCertTree checkLeaf buildTM3 bl l && verifyCertTree checkLeaf buildTM3 br r

/-- Soundness of the abstract 5D branch-and-bound + poly-reuse certificate tree verifier. -/
theorem verifyCertTree_sound
    {P : (Fin 5 → ℝ) → Prop}
    {g : (Fin 5 → ℝ) → ℝ}
    {checkLeaf : Nat → Box5 → Bool}
    {buildTM3 : Box5 → TM3_5}
    (hLeaf : ∀ tag B, checkLeaf tag B = true → ∀ x, B.Mem x → P x)
    (hTM3 : ∀ B, (buildTM3 B).Mem (fun z => g (B.affineMap z)))
    (hPos : ∀ x, 0 < g x → P x)
    (tree : CertTree) :
    ∀ B, verifyCertTree checkLeaf buildTM3 B tree = true → ∀ x, B.Mem x → P x := by
  induction tree with
  | leaf tag =>
    intro B hok x hx
    exact hLeaf tag B hok x hx
  | reuse sub =>
    intro B hok x hx
    obtain ⟨z, hz, hzx⟩ := Box5.exists_affine_preimage hx
    have hgt := verifyReuseTM3_sound sub (hTM3 B) hok z hz
    rw [hzx] at hgt
    exact hPos x hgt
  | splitHalf ax l r ihl ihr =>
    intro B hok x hx
    simp only [verifyCertTree, Bool.and_eq_true] at hok
    rcases B.mem_splitAt ax ((B.lo ax + B.hi ax) >>> 1) hx with hl | hr
    · exact ihl _ hok.1 x hl
    · exact ihr _ hok.2 x hr
  | splitAt ax mid l r ihl ihr =>
    intro B hok x hx
    simp only [verifyCertTree, Bool.and_eq_true] at hok
    rcases B.mem_splitAt ax mid hx with hl | hr
    · exact ihl _ hok.1 x hl
    · exact ihr _ hok.2 x hr

/-! ### 6. Pure-Kernel Self-Test (`decide +kernel`, Zero Extra Axioms) -/

/-- Self-test verifying `TM2_5`, `TM3_5`, `sqrtExact`, `invCube`, `restrictHalf`, and
`verifyCertTree` end-to-end inside Lean's kernel on a nontrivial rational function. -/
private def kernelSelfTest : Bool :=
  let hi := BIAS + (SCALE >>> 2)
  let B : Box5 := ⟨BIAS, hi, BIAS, hi, BIAS, hi, BIAS, hi, BIAS, hi⟩
  -- Check f(x) = 2 - (1 + x0^2 + x1^2)⁻¹^3 + √(x2 + 1) > 0 on [0, 1/4]^5 via TM3_5 + PolyReuseTree!
  let buildTM3 (box : Box5) : TM3_5 :=
    let x0 := box.coordTM3 0
    let x1 := box.coordTM3 1
    let x2 := box.coordTM3 2
    let d := (TM3_5.const ONE).add (x0.sq.add x1.sq)
    let r := (TM3_5.const (BIAS + 2 * SCALE)).sub d.invCube
    r.add ((x2.add (TM3_5.const ONE)).sqrtExact)
  let tree : CertTree := .splitHalf 0 (.reuse (.split 1 .leaf .leaf)) (.reuse .leaf)
  let okTree := verifyCertTree (fun _ _ => false) buildTM3 B tree
  -- Also test TM2_5 inv/invCube/sqrtExact on [0, 1/4]^5:
  let t2 := (B.coordTM2 0).add (TM2_5.const ONE)
  let okTM2 := ((t2.sqrtExact.add t2.inv).add t2.invCube).isPos
  okTree && okTM2

theorem kernelSelfTest_ok : kernelSelfTest = true := by decide +kernel

end Protect4.Wide
