import Mathlib

/-!
# Verified 5-Variable Homogeneous-Remainder Taylor Model (`HTaylor<5, 7>`) + 20×20 SOS Engine

This module provides a pure-kernel (`decide +kernel`, zero extra axioms) rigorous multivariate
Taylor model of total degree `K = 7` in 5 variables (`792` monomials) together with a
20×20 weighted-box Sum-of-Squares + Gershgorin/Frobenius local positivity verifier.
-/

namespace Protect4.HTaylor5

/-! ## Section 1: Fixed-Point & SWAR Packed-Slot Primitives -/

/-- Bits per packed monomial slot. -/
def W : Nat := 256

/-- Guard bit position inside each slot (`W - 1`). -/
def W1 : Nat := 255

/-- Fixed-point fractional bits (`scale = 2^64`). -/
def B_SHIFT : Nat := 64

/-- Retained bits after right-shifting by `B_SHIFT` (`W - B_SHIFT`). -/
def KEEP_BITS : Nat := 192

/-- Log2 of total slot capacity (`2^12 = 4096 > 7 * 512 = 3584`). -/
def LOG_SLOTS : Nat := 12

/-- Total slot capacity (`4096`). -/
def N_SLOTS : Nat := 4096

/-- Fixed-point scale `2^64` as a `Nat`. -/
def SCALE : Nat := Nat.shiftLeft 1 B_SHIFT

/-- Slot base `2^256` as a `Nat`. -/
def BASE : Nat := Nat.shiftLeft 1 W

/-- Half-slot guard bound `2^255` as a `Nat`. -/
def HALF : Nat := Nat.shiftLeft 1 W1

/-- Safe per-degree L1 bound `2^120` ensuring `8 * M_LIMIT^2 < 2^243 < 2^255`. -/
def M_LIMIT : Nat := Nat.shiftLeft 1 120

/-- Fixed-point scale `2^64` as a real number. -/
noncomputable def S_REAL : ℝ := (SCALE : ℝ)

-- Bridge lemmas from direct-`Nat` kernel primitives to standard arithmetic/bitwise operators.
private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl
private lemma nat_land_eq (a b : Nat) : Nat.land a b = a &&& b := rfl
private lemma nat_shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
private lemma nat_shr_eq (a b : Nat) : Nat.shiftRight a b = a / 2 ^ b := Nat.shiftRight_eq_div_pow a b

lemma SCALE_eq : SCALE = 2 ^ 64 := by decide
lemma BASE_eq : BASE = 2 ^ W := by decide
lemma HALF_eq : HALF = 2 ^ W1 := by decide
lemma M_LIMIT_eq : M_LIMIT = 2 ^ 120 := by decide

lemma S_REAL_pos : (0 : ℝ) < S_REAL := by
  unfold S_REAL; exact Nat.cast_pos.mpr (by rw [SCALE_eq]; exact Nat.two_pow_pos 64)

lemma cast_SCALE : (SCALE : ℝ) = S_REAL := rfl

lemma S_REAL_eq_two_pow : S_REAL = (2 : ℝ) ^ (64 : Nat) := by
  rw [← cast_SCALE, SCALE_eq]; exact Nat.cast_pow 2 64

/-- Extract slot `s` (a `W`-bit unsigned integer) from packed `Nat` `x`. -/
@[inline] def slot (x s : Nat) : Nat :=
  Nat.mod (Nat.shiftRight x (Nat.mul s W)) BASE

lemma slot_eq_div_mod (x s : Nat) : slot x s = (x / 2 ^ (s * W)) % 2 ^ W := by
  simp only [slot, BASE_eq, nat_mod_eq, nat_shr_eq, nat_mul_eq]

lemma slot_lt (x s : Nat) : slot x s < 2 ^ W := by
  rw [slot_eq_div_mod]
  exact Nat.mod_lt _ (by positivity)

lemma slot_zero (s : Nat) : slot 0 s = 0 := by
  simp [slot_eq_div_mod]

lemma slot_eq_zero_of_lt {x s : Nat} (hx : x < 2 ^ (s * W)) : slot x s = 0 := by
  rw [slot_eq_div_mod, Nat.div_eq_of_lt hx, Nat.zero_mod]

lemma slot_div_base (x s : Nat) : slot (x / 2 ^ W) s = slot x (s + 1) := by
  rw [slot_eq_div_mod, slot_eq_div_mod, Nat.div_div_eq_div_mul, ← pow_add]
  congr 2; ring

lemma testBit_slot (x s j : Nat) :
    (slot x s).testBit j = (decide (j < W) && x.testBit (s * W + j)) := by
  rw [slot_eq_div_mod, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, add_comm]

/-- If `x < 2^(n * W)` then `x` equals the base-`2^W` expansion of its first `n` slots. -/
lemma sum_slot_eq (n : Nat) : ∀ x : Nat, x < 2 ^ (n * W) →
    ∑ s ∈ Finset.range n, slot x s * (2 ^ W) ^ s = x := by
  induction n with
  | zero =>
    intro x hx
    simp only [zero_mul, pow_zero, Nat.lt_one_iff] at hx
    simp [hx]
  | succ n ih =>
    intro x hx
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one]
    have hdiv_lt : x / 2 ^ W < 2 ^ (n * W) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      simpa [Nat.succ_mul, add_comm] using hx
    have h1 : ∑ s ∈ Finset.range n, slot x (s + 1) * (2 ^ W) ^ (s + 1) =
        (∑ s ∈ Finset.range n, slot (x / 2 ^ W) s * (2 ^ W) ^ s) * 2 ^ W := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [slot_div_base, pow_succ]; ring
    rw [h1, ih (x / 2 ^ W) hdiv_lt]
    have h0 : slot x 0 = x % 2 ^ W := by simp [slot_eq_div_mod]
    rw [h0, mul_comm (x / 2 ^ W)]
    exact Nat.div_add_mod x (2 ^ W)

/-- Uniqueness of base-`2^W` digits: if every `c s < 2^W`, `slot` recovers `c`. -/
lemma slot_sum_base_lt (n : Nat) (c : Nat → Nat) (hc : ∀ s < n, c s < 2 ^ W) :
    (∑ s ∈ Finset.range n, c s * (2 ^ W) ^ s) < 2 ^ (n * W) ∧
    ∀ k, slot (∑ s ∈ Finset.range n, c s * (2 ^ W) ^ s) k = if k < n then c k else 0 := by
  induction n generalizing c with
  | zero =>
    simp [slot_zero]
  | succ n ih =>
    have hc' : ∀ s < n, c (s + 1) < 2 ^ W := fun s hs => hc (s + 1) (Nat.succ_lt_succ hs)
    obtain ⟨hlt, hslot⟩ := ih (fun s => c (s + 1)) hc'
    set S := ∑ s ∈ Finset.range n, c (s + 1) * (2 ^ W) ^ s
    have hrew : ∑ s ∈ Finset.range (n + 1), c s * (2 ^ W) ^ s = c 0 + 2 ^ W * S := by
      rw [Finset.sum_range_succ', add_comm]
      simp only [pow_zero, mul_one]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [pow_succ]; ring
    have hc0 : c 0 < 2 ^ W := hc 0 (Nat.zero_lt_succ n)
    rw [hrew]
    constructor
    · calc c 0 + 2 ^ W * S
          < 2 ^ W + 2 ^ W * S := Nat.add_lt_add_right hc0 _
        _ = 2 ^ W * (S + 1) := by ring
        _ ≤ 2 ^ W * 2 ^ (n * W) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hlt)
        _ = 2 ^ ((n + 1) * W) := by rw [← pow_add, Nat.succ_mul, add_comm]
    · intro k
      cases k with
      | zero =>
        simp only [Nat.zero_lt_succ, ↓reduceIte, slot_eq_div_mod, zero_mul, pow_zero, Nat.div_one]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc0]
      | succ k =>
        rw [← slot_div_base]
        have hdiv : (c 0 + 2 ^ W * S) / 2 ^ W = S := by
          rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hc0, zero_add]
        rw [hdiv, hslot k]
        by_cases hk : k < n
        · simp [hk, Nat.succ_lt_succ hk]
        · have hk' : ¬ k + 1 < n + 1 := by omega
          simp [hk, hk']

/-- Exact slot-wise addition when no slot overflows `2^W`. -/
lemma slot_add_of_lt {a b : Nat} (h : ∀ s, slot a s + slot b s < 2 ^ W) :
    ∀ s, slot (a + b) s = slot a s + slot b s := by
  intro s
  induction s generalizing a b with
  | zero =>
    have h0 := h 0
    simp only [slot_eq_div_mod, zero_mul, pow_zero, Nat.div_one] at h0 ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
  | succ s ih =>
    have h0 := h 0
    simp only [slot_eq_div_mod, zero_mul, pow_zero, Nat.div_one] at h0
    have hdiv : (a + b) / 2 ^ W = a / 2 ^ W + b / 2 ^ W := by
      have ha := (Nat.div_add_mod a (2 ^ W)).symm
      have hb := (Nat.div_add_mod b (2 ^ W)).symm
      have heq : a + b = (a % 2 ^ W + b % 2 ^ W) + 2 ^ W * (a / 2 ^ W + b / 2 ^ W) := by
        linarith
      rw [heq, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h0, zero_add]
    rw [← slot_div_base, hdiv, ← slot_div_base a, ← slot_div_base b]
    exact ih fun t => by rw [slot_div_base, slot_div_base]; exact h (t + 1)

/-- Exact bound on `a + b` when both are `< 2^(n * W)` and no slot overflows `2^W`. -/
lemma add_lt_of_slot_add_lt {n a b : Nat} (ha : a < 2 ^ (n * W)) (hb : b < 2 ^ (n * W))
    (h : ∀ s < n, slot a s + slot b s < 2 ^ W) :
    a + b < 2 ^ (n * W) ∧ ∀ s, slot (a + b) s = slot a s + slot b s := by
  have hall : ∀ s, slot a s + slot b s < 2 ^ W := by
    intro s
    by_cases hs : s < n
    · exact h s hs
    · have hle : n * W ≤ s * W := Nat.mul_le_mul_right W (Nat.le_of_not_lt hs)
      have ha0 : slot a s = 0 := slot_eq_zero_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hle))
      have hb0 : slot b s = 0 := slot_eq_zero_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) hle))
      rw [ha0, hb0]; positivity
  have hsum : a + b = ∑ s ∈ Finset.range n, (slot a s + slot b s) * (2 ^ W) ^ s := by
    conv_lhs => rw [← sum_slot_eq n a ha, ← sum_slot_eq n b hb]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => (add_mul _ _ _).symm
  constructor
  · rw [hsum]
    exact (slot_sum_base_lt n (fun s => slot a s + slot b s) h).1
  · exact slot_add_of_lt hall

/-- Exact slot-wise subtraction when both `a, b < 2^(n * W)` and `slot b s ≤ slot a s`. -/
lemma sub_lt_of_slot_le {n a b : Nat} (ha : a < 2 ^ (n * W)) (hb : b < 2 ^ (n * W))
    (h : ∀ s < n, slot b s ≤ slot a s) :
    a - b < 2 ^ (n * W) ∧ ∀ s, slot (a - b) s = slot a s - slot b s := by
  set c : Nat → Nat := fun s => slot a s - slot b s
  have hc : ∀ s < n, c s < 2 ^ W := fun s _ => lt_of_le_of_lt (Nat.sub_le _ _) (slot_lt a s)
  obtain ⟨hXlt, hXslot⟩ := slot_sum_base_lt n c hc
  set X := ∑ s ∈ Finset.range n, c s * (2 ^ W) ^ s
  have hXadd : X + b = a := by
    rw [← sum_slot_eq n b hb, ← sum_slot_eq n a ha]
    dsimp only [X, c]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hle := h s (Finset.mem_range.mp hs)
    rw [← add_mul, Nat.sub_add_cancel hle]
  have hsub : a - b = X := by omega
  rw [hsub]
  refine ⟨hXlt, fun s => ?_⟩
  rw [hXslot s]
  by_cases hs : s < n
  · simp [hs, c]
  · have hle : n * W ≤ s * W := Nat.mul_le_mul_right W (Nat.le_of_not_lt hs)
    have ha0 : slot a s = 0 := slot_eq_zero_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hle))
    have hb0 : slot b s = 0 := slot_eq_zero_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) hle))
    simp [hs, ha0, hb0]

/-- Slot-wise bitwise AND. -/
lemma slot_land (a b s : Nat) : slot (a &&& b) s = (slot a s) &&& (slot b s) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and, testBit_slot]
  by_cases hj : j < W <;> simp [hj]

lemma land_lt_of_left_lt {a b B : Nat} (ha : a < B) : a &&& b < B :=
  lt_of_le_of_lt Nat.and_le_left ha

/-- Exact slot-wise Kronecker convolution via `Nat.mul` when L1 product `< 2^W`. -/
lemma slot_mul_of_sum_lt {n a b : Nat} (ha : a < 2 ^ (n * W)) (hb : b < 2 ^ (n * W))
    (hsum : (∑ i ∈ Finset.range n, slot a i) * (∑ j ∈ Finset.range n, slot b j) < 2 ^ W) :
    a * b < 2 ^ ((2 * n) * W) ∧
    ∀ s, slot (a * b) s = ∑ i ∈ Finset.range (s + 1), slot a i * slot b (s - i) := by
  set c : Nat → Nat := fun s => ∑ i ∈ Finset.range (s + 1), slot a i * slot b (s - i)
  have ha0 : ∀ i, n ≤ i → slot a i = 0 := fun i hi =>
    slot_eq_zero_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right W hi)))
  have hb0 : ∀ j, n ≤ j → slot b j = 0 := fun j hj =>
    slot_eq_zero_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right W hj)))
  have hc_lt : ∀ s, c s < 2 ^ W := by
    intro s
    refine lt_of_le_of_lt ?_ hsum
    have hle1 : c s ≤ ∑ i ∈ Finset.range n, slot a i * (∑ j ∈ Finset.range n, slot b j) := by
      have hrew : c s = ∑ i ∈ Finset.range (s + 1),
          if i < n ∧ s - i < n then slot a i * slot b (s - i) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h1 : i < n
        · by_cases h2 : s - i < n
          · simp [h1, h2]
          · simp [h1, h2, hb0 (s - i) (Nat.le_of_not_lt h2)]
        · simp [h1, ha0 i (Nat.le_of_not_lt h1)]
      rw [hrew]
      have hsub : ∑ i ∈ Finset.range (s + 1),
            (if i < n ∧ s - i < n then slot a i * slot b (s - i) else 0)
          ≤ ∑ i ∈ Finset.range n,
            (if i ≤ s ∧ s - i < n then slot a i * slot b (s - i) else 0) := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
        omega
      refine le_trans hsub (Finset.sum_le_sum fun i _ => ?_)
      split_ifs with hcond
      · exact Nat.mul_le_mul_left _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hcond.2))
      · exact Nat.zero_le _
    rw [← Finset.sum_mul] at hle1
    exact hle1
  have hab : a * b = ∑ s ∈ Finset.range (2 * n), c s * (2 ^ W) ^ s := by
    rw [← sum_slot_eq n a ha, ← sum_slot_eq n b hb, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have h1 : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, slot a i * (2 ^ W) ^ i * (slot b j * (2 ^ W) ^ j)
        = ∑ p ∈ Finset.range n ×ˢ Finset.range n, (slot a p.1 * slot b p.2) * (2 ^ W) ^ (p.1 + p.2) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add]; ring
    rw [h1]
    have hfib : ∑ p ∈ Finset.range n ×ˢ Finset.range n, (slot a p.1 * slot b p.2) * (2 ^ W) ^ (p.1 + p.2)
        = ∑ s ∈ Finset.range (2 * n),
            ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 = s),
              (slot a p.1 * slot b p.2) * (2 ^ W) ^ (p.1 + p.2) := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
      simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
      omega
    rw [hfib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h2 : ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 = s),
          (slot a p.1 * slot b p.2) * (2 ^ W) ^ (p.1 + p.2)
        = (∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 = s),
            slot a p.1 * slot b p.2) * (2 ^ W) ^ s := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [h2]
    congr 1
    dsimp only [c]
    symm
    have hbij : ∑ i ∈ (Finset.range (s + 1)).filter (fun i => i < n ∧ s - i < n),
          slot a i * slot b (s - i)
        = ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 = s),
          slot a p.1 * slot b p.2 := by
      refine Finset.sum_bij (fun i _ => (i, s - i)) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hi ⊢
        omega
      · intro i₁ _ i₂ _ h; exact congrArg Prod.fst h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        refine ⟨p.1, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range]; omega
        · exact Prod.ext rfl (by omega)
      · intro i _; rfl
    rw [← hbij]
    rw [← Finset.sum_subset (Finset.filter_subset (fun i => i < n ∧ s - i < n) (Finset.range (s + 1)))]
    intro i hi hni
    simp only [Finset.mem_filter, Finset.mem_range, not_and] at hi hni
    by_cases h1 : i < n
    · have h2 : n ≤ s - i := Nat.le_of_not_lt (hni hi h1)
      simp [hb0 (s - i) h2]
    · simp [ha0 i (Nat.le_of_not_lt h1)]
  obtain ⟨hlt, hslot⟩ := slot_sum_base_lt (2 * n) c (fun s _ => hc_lt s)
  rw [hab]
  refine ⟨hlt, fun s => ?_⟩
  rw [hslot s]
  by_cases hs : s < 2 * n
  · simp [hs, c]
  · simp only [hs, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h1 : i < n
    · have h2 : n ≤ s - i := by omega
      simp [hb0 (s - i) h2]
    · simp [ha0 i (Nat.le_of_not_lt h1)]

/-- Replicate a `W`-bit atom across `2^k` consecutive `W`-bit slots. -/
def repSlots : Nat → Nat → Nat
  | 0, atom => atom
  | k + 1, atom =>
    let sub := repSlots k atom
    Nat.add sub (Nat.shiftLeft sub (Nat.shiftLeft W k))

lemma repSlots_spec (k atom : Nat) (ha : atom < 2 ^ W) :
    repSlots k atom < 2 ^ (2 ^ k * W) ∧
    ∀ s, slot (repSlots k atom) s = if s < 2 ^ k then atom else 0 := by
  induction k with
  | zero =>
    simp only [repSlots, pow_zero, one_mul]
    refine ⟨ha, fun s => ?_⟩
    cases s with
    | zero => simp [slot_eq_div_mod, Nat.mod_eq_of_lt ha]
    | succ s =>
      have hnot : ¬ s + 1 < 1 := by omega
      simp only [hnot, ↓reduceIte]
      exact slot_eq_zero_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left W (Nat.succ_pos s))))
  | succ k ih =>
    obtain ⟨hlt, hslot⟩ := ih
    set sub := repSlots k atom
    have hval : repSlots (k + 1) atom = sub + sub * 2 ^ (2 ^ k * W) := by
      simp only [repSlots, nat_add_eq, nat_shl_eq, sub]
      rw [mul_comm W (2 ^ k)]
    have hlt' : repSlots (k + 1) atom < 2 ^ (2 ^ (k + 1) * W) := by
      rw [hval]
      have hpow : 2 ^ (2 ^ (k + 1) * W) = 2 ^ (2 ^ k * W) * 2 ^ (2 ^ k * W) := by
        rw [← pow_add, ← two_mul, ← mul_assoc, ← pow_succ']
      rw [hpow]
      have hstep : sub + sub * 2 ^ (2 ^ k * W) < (sub + 1) * 2 ^ (2 ^ k * W) := by
        rw [add_mul, one_mul, add_comm (sub * _)]
        exact Nat.add_lt_add_right hlt _
      exact lt_of_lt_of_le hstep (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt))
    refine ⟨hlt', fun s => ?_⟩
    rw [hval]
    by_cases h1 : s < 2 ^ k
    · have h1' : s < 2 ^ (k + 1) := lt_trans h1 (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k))
      simp only [h1', ↓reduceIte]
      rw [slot_eq_div_mod]
      have hdiv : (sub + sub * 2 ^ (2 ^ k * W)) / 2 ^ (s * W)
          = sub / 2 ^ (s * W) + sub * 2 ^ ((2 ^ k - s) * W) := by
        have hfac : sub * 2 ^ (2 ^ k * W) = (sub * 2 ^ ((2 ^ k - s) * W)) * 2 ^ (s * W) := by
          rw [mul_assoc, ← pow_add, ← add_mul, Nat.sub_add_cancel (Nat.le_of_lt h1)]
        rw [hfac, Nat.add_mul_div_right _ _ (by positivity)]
      rw [hdiv]
      have hmod : (sub * 2 ^ ((2 ^ k - s) * W)) % 2 ^ W = 0 := by
        have hge : 1 ≤ 2 ^ k - s := by omega
        have hdvd : 2 ^ W ∣ 2 ^ ((2 ^ k - s) * W) :=
          Nat.pow_dvd_pow 2 (Nat.le_mul_of_pos_left W hge)
        exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd _)
      rw [Nat.add_mod, hmod, add_zero, Nat.mod_mod, ← slot_eq_div_mod, hslot s]
      simp [h1]
    · by_cases h2 : s < 2 ^ (k + 1)
      · simp only [h2, ↓reduceIte]
        rw [slot_eq_div_mod]
        have hle : 2 ^ k ≤ s := Nat.le_of_not_lt h1
        have hdiv : (sub + sub * 2 ^ (2 ^ k * W)) / 2 ^ (s * W) = sub / 2 ^ ((s - 2 ^ k) * W) := by
          have hsp : 2 ^ (s * W) = 2 ^ (2 ^ k * W) * 2 ^ ((s - 2 ^ k) * W) := by
            rw [← pow_add, ← add_mul, Nat.add_sub_of_le hle]
          rw [hsp, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
              Nat.div_eq_of_lt hlt, zero_add]
        rw [hdiv, ← slot_eq_div_mod, hslot (s - 2 ^ k)]
        have hsub_lt : s - 2 ^ k < 2 ^ k := by rw [pow_succ] at h2; omega
        simp [hsub_lt]
      · simp only [h2, ↓reduceIte]
        have hle : 2 ^ (k + 1) * W ≤ s * W := Nat.mul_le_mul_right W (Nat.le_of_not_lt h2)
        exact slot_eq_zero_of_lt (lt_of_lt_of_le (by rw [← hval]; exact hlt')
          (Nat.pow_le_pow_right (by norm_num) hle))

/-- SWAR guard-bit mask: bit `255` set in all `4096` slots. -/
def TOP_BITS : Nat := repSlots LOG_SLOTS HALF

/-- SWAR lower-`255`-bit mask across all `4096` slots. -/
def ALL_LO : Nat := repSlots LOG_SLOTS (Nat.sub HALF 1)

/-- SWAR mask keeping the lower `192` bits of all `4096` slots after right-shifting by `64`. -/
def MASK_KEEP : Nat := repSlots LOG_SLOTS (Nat.sub (Nat.shiftLeft 1 KEEP_BITS) 1)

private lemma two_pow_12_eq_N_SLOTS : 2 ^ 12 = N_SLOTS := rfl

lemma TOP_BITS_spec :
    TOP_BITS < 2 ^ (N_SLOTS * W) ∧
    ∀ s, slot TOP_BITS s = if s < N_SLOTS then 2 ^ W1 else 0 := by
  have h := repSlots_spec 12 (2 ^ W1) (by rw [W1, W]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
  rw [two_pow_12_eq_N_SLOTS] at h
  rw [TOP_BITS, LOG_SLOTS, HALF_eq]
  exact h

lemma ALL_LO_spec :
    ALL_LO < 2 ^ (N_SLOTS * W) ∧
    ∀ s, slot ALL_LO s = if s < N_SLOTS then 2 ^ W1 - 1 else 0 := by
  have hlt : 2 ^ W1 - 1 < 2 ^ W :=
    lt_of_le_of_lt (Nat.sub_le _ _) (by rw [W1, W]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
  have h := repSlots_spec 12 (2 ^ W1 - 1) hlt
  rw [two_pow_12_eq_N_SLOTS] at h
  rw [ALL_LO, LOG_SLOTS, nat_sub_eq, HALF_eq]
  exact h

lemma MASK_KEEP_spec :
    MASK_KEEP < 2 ^ (N_SLOTS * W) ∧
    ∀ s, slot MASK_KEEP s = if s < N_SLOTS then 2 ^ KEEP_BITS - 1 else 0 := by
  have hlt : 2 ^ KEEP_BITS - 1 < 2 ^ W :=
    lt_of_le_of_lt (Nat.sub_le _ _) (by rw [KEEP_BITS, W]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
  have h := repSlots_spec 12 (2 ^ KEEP_BITS - 1) hlt
  rw [two_pow_12_eq_N_SLOTS] at h
  have h1 : Nat.sub (Nat.shiftLeft 1 KEEP_BITS) 1 = 2 ^ KEEP_BITS - 1 := by
    rw [nat_sub_eq, nat_shl_eq, one_mul]
  rw [MASK_KEEP, LOG_SLOTS, h1]
  exact h

/-- Branchless SWAR slot-wise right-shift by `B_SHIFT = 64` across all `4096` slots. -/
@[inline] def shiftSlots (x : Nat) : Nat :=
  Nat.land (Nat.shiftRight x B_SHIFT) MASK_KEEP

lemma shiftSlots_spec {x : Nat} (hx : x < 2 ^ (N_SLOTS * W)) :
    shiftSlots x < 2 ^ (N_SLOTS * W) ∧
    ∀ s, slot (shiftSlots x) s = slot x s / 2 ^ B_SHIFT := by
  have hmk := MASK_KEEP_spec
  have hlt : shiftSlots x < 2 ^ (N_SLOTS * W) := by
    rw [shiftSlots, nat_land_eq, Nat.and_comm]
    exact land_lt_of_left_lt hmk.1
  refine ⟨hlt, fun s => ?_⟩
  apply Nat.eq_of_testBit_eq
  intro j
  rw [shiftSlots, nat_land_eq, nat_shr_eq, slot_land, Nat.testBit_and, hmk.2 s,
      testBit_slot, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, testBit_slot]
  by_cases hs : s < N_SLOTS
  · simp only [hs, ↓reduceIte]
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hj : j < KEEP_BITS
    · have hjW : j < W := by unfold KEEP_BITS W at *; omega
      have hjb : B_SHIFT + j < W := by unfold KEEP_BITS B_SHIFT W at *; omega
      have hadd : s * W + j + B_SHIFT = s * W + (B_SHIFT + j) := by omega
      have hadd2 : j + B_SHIFT = B_SHIFT + j := by omega
      simp [hj, hjW, hjb, hadd, hadd2]
    · have hjb : ¬ j + B_SHIFT < W := by unfold KEEP_BITS B_SHIFT W at *; omega
      simp [hj, hjb]
  · simp only [hs, ↓reduceIte, Nat.zero_testBit, Bool.and_false]
    have hle : N_SLOTS * W ≤ s * W := Nat.mul_le_mul_right W (Nat.le_of_not_lt hs)
    have htb : x.testBit (s * W + (j + B_SHIFT)) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [htb]

/-- Branchless SWAR slot-wise cancellation of `(p, n)` across all `4096` slots. -/
@[inline] def cancelOnly (p n : Nat) : Nat × Nat :=
  let diff_pn := Nat.sub (Nat.add TOP_BITS p) n
  let geBit := Nat.land diff_pn TOP_BITS
  let geMask := Nat.sub geBit (Nat.shiftRight geBit W1)
  let p_clean := Nat.land diff_pn geMask
  let diff_np := Nat.sub (Nat.add TOP_BITS n) p
  let ltMask := Nat.sub ALL_LO geMask
  let n_clean := Nat.land diff_np ltMask
  (p_clean, n_clean)

/-- Branchless SWAR cancellation followed by right-shift by `B_SHIFT = 64`. -/
@[inline] def cancelAndShift (p n : Nat) : Nat × Nat :=
  let c := cancelOnly p n
  (shiftSlots c.1, shiftSlots c.2)

private lemma land_pow_two_sub_one (x k : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]

private lemma land_pow_two (x k : Nat) :
    x &&& (2 ^ k) = if x.testBit k then 2 ^ k else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases h : k = j
  · subst h; cases x.testBit k <;> simp
  · cases x.testBit k <;> simp [h]

lemma cancelOnly_spec {p n : Nat}
    (hp : p < 2 ^ (N_SLOTS * W)) (hn : n < 2 ^ (N_SLOTS * W))
    (hp_lt : ∀ s < N_SLOTS, slot p s < 2 ^ W1)
    (hn_lt : ∀ s < N_SLOTS, slot n s < 2 ^ W1) :
    (cancelOnly p n).1 < 2 ^ (N_SLOTS * W) ∧
    (cancelOnly p n).2 < 2 ^ (N_SLOTS * W) ∧
    (∀ s, slot (cancelOnly p n).1 s = slot p s - slot n s) ∧
    (∀ s, slot (cancelOnly p n).2 s = slot n s - slot p s) := by
  have htop := TOP_BITS_spec
  have hall := ALL_LO_spec
  have hp0 : ∀ s, N_SLOTS ≤ s → slot p s = 0 := fun s hs =>
    slot_eq_zero_of_lt (lt_of_lt_of_le hp (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right W hs)))
  have hn0 : ∀ s, N_SLOTS ≤ s → slot n s = 0 := fun s hs =>
    slot_eq_zero_of_lt (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right W hs)))
  have hW : 2 ^ W = 2 ^ W1 + 2 ^ W1 := by unfold W W1; ring
  have htp := add_lt_of_slot_add_lt htop.1 hp (fun s hs => by
    rw [htop.2 s]; simp only [hs, ↓reduceIte]; have := hp_lt s hs; omega)
  have htn := add_lt_of_slot_add_lt htop.1 hn (fun s hs => by
    rw [htop.2 s]; simp only [hs, ↓reduceIte]; have := hn_lt s hs; omega)
  set diff_pn := TOP_BITS + p - n
  set diff_np := TOP_BITS + n - p
  have hdpn := sub_lt_of_slot_le htp.1 hn (fun s hs => by
    rw [htp.2 s, htop.2 s]; simp only [hs, ↓reduceIte]; have := hn_lt s hs; omega)
  have hdnp := sub_lt_of_slot_le htn.1 hp (fun s hs => by
    rw [htn.2 s, htop.2 s]; simp only [hs, ↓reduceIte]; have := hp_lt s hs; omega)
  set geBit := diff_pn &&& TOP_BITS
  have hgeBit_lt : geBit < 2 ^ (N_SLOTS * W) :=
    land_lt_of_left_lt hdpn.1
  have hgeBit_slot : ∀ s, slot geBit s = if s < N_SLOTS ∧ slot n s ≤ slot p s then 2 ^ W1 else 0 := by
    intro s
    rw [slot_land, hdpn.2 s, htp.2 s, htop.2 s]
    by_cases hs : s < N_SLOTS
    · simp only [hs, ↓reduceIte, true_and]
      rw [land_pow_two]
      have hp' := hp_lt s hs; have hn' := hn_lt s hs
      have htb : (2 ^ W1 + slot p s - slot n s).testBit W1 = decide (slot n s ≤ slot p s) := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        by_cases hle : slot n s ≤ slot p s
        · have hdiv : (2 ^ W1 + slot p s - slot n s) / 2 ^ W1 = 1 :=
            Nat.div_eq_of_lt_le (by omega) (by omega)
          simp [hle, hdiv]
        · have hdiv : (2 ^ W1 + slot p s - slot n s) / 2 ^ W1 = 0 :=
            Nat.div_eq_of_lt (by omega)
          simp [hle, hdiv]
      rw [htb]
      by_cases hle : slot n s ≤ slot p s <;> simp [hle]
    · simp [hs]
  set geShift := geBit / 2 ^ W1
  have hgeShift_lt : geShift < 2 ^ (N_SLOTS * W) :=
    lt_of_le_of_lt (Nat.div_le_self _ _) hgeBit_lt
  have hgeShift_slot : ∀ s, slot geShift s = if s < N_SLOTS ∧ slot n s ≤ slot p s then 1 else 0 := by
    intro s
    apply Nat.eq_of_testBit_eq
    intro j
    rw [testBit_slot, Nat.testBit_div_two_pow]
    by_cases hj0 : j = 0
    · subst hj0
      have h0W : 0 < W := by decide
      have hW1W : W1 < W := by decide
      have htb := testBit_slot geBit s W1
      simp only [hW1W, decide_true, Bool.true_and] at htb
      simp only [h0W, decide_true, Bool.true_and, add_zero]
      rw [← htb, hgeBit_slot s]
      split_ifs <;> simp
    · have h1 : (if s < N_SLOTS ∧ slot n s ≤ slot p s then (1 : Nat) else 0).testBit j = false := by
        split_ifs
        · rw [Bool.eq_false_iff]; intro ht
          exact hj0 (Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht)
        · simp
      rw [h1]
      by_cases hjW : j < W
      · simp only [hjW, decide_true, Bool.true_and]
        have hpos : s * W + j + W1 = (s + 1) * W + (j - 1) := by unfold W W1 at *; omega
        rw [hpos]
        have hltW : j - 1 < W := by omega
        have htb := testBit_slot geBit (s + 1) (j - 1)
        simp only [hltW, decide_true, Bool.true_and] at htb
        rw [← htb, hgeBit_slot (s + 1)]
        have hne : W1 ≠ j - 1 := by unfold W W1 at *; omega
        split_ifs <;> simp [hne]
      · simp [hjW]
  set geMask := geBit - geShift
  have hgeMask := sub_lt_of_slot_le hgeBit_lt hgeShift_lt (fun s _ => by
    rw [hgeBit_slot s, hgeShift_slot s]
    split_ifs <;> [exact Nat.one_le_two_pow; exact le_refl 0])
  have hgeMask_slot : ∀ s, slot geMask s = if s < N_SLOTS ∧ slot n s ≤ slot p s then 2 ^ W1 - 1 else 0 := by
    intro s
    rw [hgeMask.2 s, hgeBit_slot s, hgeShift_slot s]
    split_ifs <;> rfl
  set ltMask := ALL_LO - geMask
  have hltMask := sub_lt_of_slot_le hall.1 hgeMask.1 (fun s hs => by
    rw [hall.2 s, hgeMask_slot s]
    simp only [hs, ↓reduceIte, true_and]
    split_ifs <;> omega)
  have hltMask_slot : ∀ s, slot ltMask s = if s < N_SLOTS ∧ ¬ slot n s ≤ slot p s then 2 ^ W1 - 1 else 0 := by
    intro s
    rw [hltMask.2 s, hall.2 s, hgeMask_slot s]
    by_cases hs : s < N_SLOTS
    · by_cases hle : slot n s ≤ slot p s <;> simp [hs, hle]
    · simp [hs]
  have h_eq1 : (cancelOnly p n).1 = diff_pn &&& geMask := by
    simp only [cancelOnly, nat_add_eq, nat_sub_eq, nat_land_eq, nat_shr_eq, diff_pn, geBit, geShift, geMask]
  have h_eq2 : (cancelOnly p n).2 = diff_np &&& ltMask := by
    simp only [cancelOnly, nat_add_eq, nat_sub_eq, nat_land_eq, nat_shr_eq, diff_pn, diff_np, geBit, geShift, geMask, ltMask]
  rw [h_eq1, h_eq2]
  refine ⟨land_lt_of_left_lt hdpn.1,
          land_lt_of_left_lt hdnp.1, ?_, ?_⟩
  · intro s
    rw [slot_land, hdpn.2 s, htp.2 s, htop.2 s, hgeMask_slot s]
    by_cases hs : s < N_SLOTS
    · by_cases hle : slot n s ≤ slot p s
      · simp only [hs, hle, and_self, ↓reduceIte]
        rw [land_pow_two_sub_one]
        have hp' := hp_lt s hs
        have hrew : 2 ^ W1 + slot p s - slot n s = (slot p s - slot n s) + 2 ^ W1 := by omega
        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · simp only [hs, hle, and_false, ↓reduceIte, Nat.and_zero]
        omega
    · simp only [hs, false_and, ↓reduceIte, Nat.and_zero]
      rw [hp0 s (Nat.le_of_not_lt hs), hn0 s (Nat.le_of_not_lt hs)]
  · intro s
    rw [slot_land, hdnp.2 s, htn.2 s, htop.2 s, hltMask_slot s]
    by_cases hs : s < N_SLOTS
    · by_cases hle : slot n s ≤ slot p s
      · simp only [hs, hle, not_true_eq_false, and_false, ↓reduceIte, Nat.and_zero]
        omega
      · simp only [hs, hle, not_false_eq_true, and_self, ↓reduceIte]
        rw [land_pow_two_sub_one]
        have hn' := hn_lt s hs
        have hrew : 2 ^ W1 + slot n s - slot p s = (slot n s - slot p s) + 2 ^ W1 := by omega
        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · simp only [hs, false_and, ↓reduceIte, Nat.and_zero]
      rw [hp0 s (Nat.le_of_not_lt hs), hn0 s (Nat.le_of_not_lt hs)]

lemma cancelAndShift_spec {p n : Nat}
    (hp : p < 2 ^ (N_SLOTS * W)) (hn : n < 2 ^ (N_SLOTS * W))
    (hp_lt : ∀ s < N_SLOTS, slot p s < 2 ^ W1)
    (hn_lt : ∀ s < N_SLOTS, slot n s < 2 ^ W1) :
    (cancelAndShift p n).1 < 2 ^ (N_SLOTS * W) ∧
    (cancelAndShift p n).2 < 2 ^ (N_SLOTS * W) ∧
    (∀ s, slot (cancelAndShift p n).1 s = (slot p s - slot n s) / 2 ^ B_SHIFT) ∧
    (∀ s, slot (cancelAndShift p n).2 s = (slot n s - slot p s) / 2 ^ B_SHIFT) := by
  obtain ⟨hpc_lt, hnc_lt, hpc_s, hnc_s⟩ := cancelOnly_spec hp hn hp_lt hn_lt
  obtain ⟨h1, h1s⟩ := shiftSlots_spec hpc_lt
  obtain ⟨h2, h2s⟩ := shiftSlots_spec hnc_lt
  refine ⟨h1, h2, fun s => ?_, fun s => ?_⟩
  · simpa [cancelAndShift, hpc_s s] using h1s s
  · simpa [cancelAndShift, hnc_s s] using h2s s

/-- Horizontal SWAR sum of `2^k` consecutive `W`-bit slots in `k` steps (zero slot loops). -/
def sumSlots : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x =>
    let sh := Nat.shiftLeft W k
    let hi := Nat.shiftRight x sh
    let lo := Nat.sub x (Nat.shiftLeft hi sh)
    sumSlots k (Nat.add lo hi)

lemma sumSlots_spec : ∀ (k x : Nat),
    x < 2 ^ (2 ^ k * W) →
    (∑ s ∈ Finset.range (2 ^ k), slot x s) < 2 ^ W →
    sumSlots k x = ∑ s ∈ Finset.range (2 ^ k), slot x s := by
  intro k
  induction k with
  | zero =>
    intro x hx _
    simp only [sumSlots, pow_zero, one_mul, Finset.range_one, Finset.sum_singleton] at hx ⊢
    rw [slot_eq_div_mod]; simp [Nat.mod_eq_of_lt hx]
  | succ k ih =>
    intro x hx hsum
    have hsh : Nat.shiftLeft W k = 2 ^ k * W := by rw [nat_shl_eq]; ring
    set sh := 2 ^ k * W
    set hi := x / 2 ^ sh
    set lo := x % 2 ^ sh
    have hval : sumSlots (k + 1) x = sumSlots k (lo + hi) := by
      simp only [sumSlots, hsh, nat_shr_eq, nat_shl_eq, nat_sub_eq, nat_add_eq]
      congr 2
      have hmod := Nat.div_add_mod x (2 ^ sh)
      have hmul : hi * 2 ^ sh = 2 ^ sh * hi := mul_comm _ _
      change x - (x / 2 ^ sh) * 2 ^ sh = lo
      dsimp only [lo, hi] at hmul ⊢
      omega
    have hpow2 : 2 ^ (2 ^ (k + 1) * W) = 2 ^ sh * 2 ^ sh := by
      rw [← pow_add, ← two_mul, ← mul_assoc]; simp only [← pow_succ']
    have hhi_lt : hi < 2 ^ sh := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← hpow2]; exact hx
    have hlo_lt : lo < 2 ^ sh := Nat.mod_lt _ (by positivity)
    have hlo_slot : ∀ s < 2 ^ k, slot lo s = slot x s := by
      intro s hs
      rw [slot_eq_div_mod, slot_eq_div_mod]
      have hle : s * W + W ≤ sh := by
        simp only [sh]
        have h1 : s + 1 ≤ 2 ^ k := hs
        calc s * W + W = (s + 1) * W := by ring
          _ ≤ 2 ^ k * W := Nat.mul_le_mul_right W h1
      have hdvd : 2 ^ (s * W) * 2 ^ W ∣ 2 ^ sh := by
        rw [← pow_add]; exact Nat.pow_dvd_pow 2 hle
      rcases hdvd with ⟨q, hq⟩
      have hrew : x = lo + 2 ^ sh * hi := by
        have hdm := Nat.div_add_mod x (2 ^ sh)
        dsimp only [lo, hi]; omega
      rw [hrew, hq]
      have hdiv : (lo + 2 ^ (s * W) * 2 ^ W * q * hi) / 2 ^ (s * W)
          = lo / 2 ^ (s * W) + 2 ^ W * (q * hi) := by
        have hfac : 2 ^ (s * W) * 2 ^ W * q * hi = 2 ^ (s * W) * (2 ^ W * (q * hi)) := by
          simp only [mul_assoc]
        rw [hfac, Nat.add_mul_div_left _ _ (by positivity)]
      rw [hdiv, Nat.add_mul_mod_self_left]
    have hhi_slot : ∀ s < 2 ^ k, slot hi s = slot x (s + 2 ^ k) := by
      intro s _
      rw [slot_eq_div_mod, slot_eq_div_mod, Nat.div_div_eq_div_mul, ← pow_add]
      have hexp : sh + s * W = (s + 2 ^ k) * W := by
        dsimp only [sh]; rw [add_comm, ← add_mul]
      rw [hexp]
    have hsplit_sum : ∑ s ∈ Finset.range (2 ^ (k + 1)), slot x s
        = ∑ s ∈ Finset.range (2 ^ k), (slot x s + slot x (s + 2 ^ k)) := by
      rw [pow_succ, mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => by rw [add_comm (2 ^ k) s]
    have hadd_lt : ∀ s < 2 ^ k, slot lo s + slot hi s < 2 ^ W := by
      intro s hs
      rw [hlo_slot s hs, hhi_slot s hs]
      have hle := Finset.single_le_sum (f := fun t => slot x t + slot x (t + 2 ^ k))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
      omega
    obtain ⟨hsum_lt, hsum_slot⟩ := add_lt_of_slot_add_lt hlo_lt hhi_lt hadd_lt
    have htot : ∑ s ∈ Finset.range (2 ^ k), slot (lo + hi) s
        = ∑ s ∈ Finset.range (2 ^ (k + 1)), slot x s := by
      rw [hsplit_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [hsum_slot s, hlo_slot s (Finset.mem_range.mp hs), hhi_slot s (Finset.mem_range.mp hs)]
    rw [hval, ih (lo + hi) hsum_lt (by rw [htot]; exact hsum), htot]

end Protect4.HTaylor5

/-! ## Section 2: Homogeneous Kronecker Monomials & `HPoly5` -/

namespace Protect4.HTaylor5

/-- Kronecker base-8 slot index for `(e₀, e₁, e₂, e₃)` (with `e₄ = d - e₀ - e₁ - e₂ - e₃`). -/
@[inline] def slotIdx (e0 e1 e2 e3 : Nat) : Nat :=
  Nat.add (Nat.mul e0 512) (Nat.add (Nat.mul e1 64) (Nat.add (Nat.mul e2 8) e3))

@[inline] def e0Of (s : Nat) : Nat := Nat.mod (Nat.div s 512) 8
@[inline] def e1Of (s : Nat) : Nat := Nat.mod (Nat.div s 64) 8
@[inline] def e2Of (s : Nat) : Nat := Nat.mod (Nat.div s 8) 8
@[inline] def e3Of (s : Nat) : Nat := Nat.mod s 8

/-- Predicate characterizing valid degree-`d` slots in `[0, 4096)`. -/
def validSlot (d s : Nat) : Prop :=
  s < N_SLOTS ∧ e0Of s + e1Of s + e2Of s + e3Of s ≤ d

instance (d s : Nat) : Decidable (validSlot d s) := by
  unfold validSlot; infer_instance

@[inline] def e4Of (d s : Nat) : Nat :=
  d - (e0Of s + e1Of s + e2Of s + e3Of s)

/-- Exact count `C(d + 4, 4)` of degree-`d` monomials in 5 variables (`d ≤ 7`). -/
def N5 : Nat → Nat
  | 0 => 1
  | 1 => 5
  | 2 => 15
  | 3 => 35
  | 4 => 70
  | 5 => 126
  | 6 => 210
  | 7 => 330
  | _ => 0

/-- Explicit list of all valid degree-`d` slot indices (exact length `N5 d`). -/
def slotList (d : Nat) : List Nat :=
  (List.range (d + 1)).flatMap fun e0 =>
    (List.range (d + 1 - e0)).flatMap fun e1 =>
      (List.range (d + 1 - e0 - e1)).flatMap fun e2 =>
        (List.range (d + 1 - e0 - e1 - e2)).map fun e3 =>
          slotIdx e0 e1 e2 e3

lemma slotIdx_decode {e0 e1 e2 e3 : Nat} (h0 : e0 < 8) (h1 : e1 < 8) (h2 : e2 < 8) (h3 : e3 < 8) :
    slotIdx e0 e1 e2 e3 < N_SLOTS ∧
    e0Of (slotIdx e0 e1 e2 e3) = e0 ∧
    e1Of (slotIdx e0 e1 e2 e3) = e1 ∧
    e2Of (slotIdx e0 e1 e2 e3) = e2 ∧
    e3Of (slotIdx e0 e1 e2 e3) = e3 := by
  set s := e0 * 512 + (e1 * 64 + (e2 * 8 + e3))
  have hs_eq : slotIdx e0 e1 e2 e3 = s := rfl
  have hd8 : s / 8 = e0 * 64 + (e1 * 8 + e2) := by
    have hr : s = e3 + 8 * (e0 * 64 + (e1 * 8 + e2)) := by dsimp [s]; ring
    rw [hr, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt h3, zero_add]
  have hm8 : s % 8 = e3 := by
    have hr : s = e3 + 8 * (e0 * 64 + (e1 * 8 + e2)) := by dsimp [s]; ring
    rw [hr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3]
  have hd64 : s / 64 = e0 * 8 + e1 := by
    have hr : s = (e2 * 8 + e3) + 64 * (e0 * 8 + e1) := by dsimp [s]; ring
    rw [hr, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (by omega), zero_add]
  have hd512 : s / 512 = e0 := by
    have hr : s = (e1 * 64 + (e2 * 8 + e3)) + 512 * e0 := by dsimp [s]; ring
    rw [hr, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (by omega), zero_add]
  rw [hs_eq]
  simp only [e0Of, e1Of, e2Of, e3Of, N_SLOTS, nat_div_eq, nat_mod_eq, hd512, hd64, hd8, hm8]
  refine ⟨by dsimp [s]; omega, Nat.mod_eq_of_lt h0, ?_, ?_, trivial⟩
  · have : e0 * 8 + e1 = e1 + 8 * e0 := by ring
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  · have : e0 * 64 + (e1 * 8 + e2) = e2 + 8 * (e0 * 8 + e1) := by ring
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]

lemma slot_reconstruct {s : Nat} (hs : s < N_SLOTS) :
    slotIdx (e0Of s) (e1Of s) (e2Of s) (e3Of s) = s := by
  have h1 : s = 8 * (s / 8) + s % 8 := (Nat.div_add_mod s 8).symm
  have h2 : s / 8 = 8 * (s / 64) + (s / 8) % 8 := by
    have : s / 64 = (s / 8) / 8 := by rw [Nat.div_div_eq_div_mul]
    rw [this]; exact (Nat.div_add_mod (s / 8) 8).symm
  have h3 : s / 64 = 8 * (s / 512) + (s / 64) % 8 := by
    have : s / 512 = (s / 64) / 8 := by rw [Nat.div_div_eq_div_mul]
    rw [this]; exact (Nat.div_add_mod (s / 64) 8).symm
  have h4 : s / 512 < 8 := by unfold N_SLOTS at hs; omega
  have h5 : (s / 512) % 8 = s / 512 := Nat.mod_eq_of_lt h4
  simp only [slotIdx, e0Of, e1Of, e2Of, e3Of, nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq, h5]
  linarith

lemma mem_slotList_iff {d s : Nat} (hd : d ≤ 7) : s ∈ slotList d ↔ validSlot d s := by
  simp only [slotList, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨e0, h0, e1, h1, e2, h2, e3, h3, rfl⟩
    obtain ⟨hlt, d0, d1e, d2e, d3e⟩ :=
      slotIdx_decode (e0 := e0) (e1 := e1) (e2 := e2) (e3 := e3)
        (by omega) (by omega) (by omega) (by omega)
    exact ⟨hlt, by rw [d0, d1e, d2e, d3e]; omega⟩
  · rintro ⟨hlt, hsum⟩
    refine ⟨e0Of s, by omega, e1Of s, by omega, e2Of s, by omega, e3Of s, by omega, ?_⟩
    exact slot_reconstruct hlt

/-- Monomial `x₀^e₀ x₁^e₁ x₂^e₂ x₃^e₃ x₄^e₄` corresponding to degree `d` and slot `s`. -/
def monom (d s : Nat) (x : Fin 5 → ℝ) : ℝ :=
  (x 0) ^ e0Of s * (x 1) ^ e1Of s * (x 2) ^ e2Of s * (x 3) ^ e3Of s * (x 4) ^ e4Of d s

lemma validSlot_add {d1 d2 i j : Nat} (hd : d1 + d2 ≤ 7)
    (hi : validSlot d1 i) (hj : validSlot d2 j) :
    validSlot (d1 + d2) (i + j) ∧
    e0Of (i + j) = e0Of i + e0Of j ∧
    e1Of (i + j) = e1Of i + e1Of j ∧
    e2Of (i + j) = e2Of i + e2Of j ∧
    e3Of (i + j) = e3Of i + e3Of j ∧
    e4Of (d1 + d2) (i + j) = e4Of d1 i + e4Of d2 j := by
  rcases hi with ⟨hi_lt, hi_sum⟩
  rcases hj with ⟨hj_lt, hj_sum⟩
  have he0 : e0Of i + e0Of j < 8 := by omega
  have he1 : e1Of i + e1Of j < 8 := by omega
  have he2 : e2Of i + e2Of j < 8 := by omega
  have he3 : e3Of i + e3Of j < 8 := by omega
  have hrec : i + j = slotIdx (e0Of i + e0Of j) (e1Of i + e1Of j)
      (e2Of i + e2Of j) (e3Of i + e3Of j) := by
    have ri := slot_reconstruct hi_lt
    have rj := slot_reconstruct hj_lt
    simp only [slotIdx, nat_add_eq, nat_mul_eq] at ri rj ⊢
    linarith
  obtain ⟨hlt, d0, d1e, d2e, d3e⟩ := slotIdx_decode he0 he1 he2 he3
  rw [← hrec] at hlt d0 d1e d2e d3e
  refine ⟨⟨hlt, by omega⟩, d0, d1e, d2e, d3e, ?_⟩
  simp only [e4Of, d0, d1e, d2e, d3e]; omega

lemma monom_add {d1 d2 i j : Nat} (hd : d1 + d2 ≤ 7)
    (hi : validSlot d1 i) (hj : validSlot d2 j) (x : Fin 5 → ℝ) :
    monom (d1 + d2) (i + j) x = monom d1 i x * monom d2 j x := by
  obtain ⟨_, h0, h1, h2, h3, h4⟩ := validSlot_add hd hi hj
  simp only [monom, h0, h1, h2, h3, h4, pow_add]
  ring

/-- `L∞` norm on `ℝ^5`. -/
def normInf (x : Fin 5 → ℝ) : ℝ :=
  Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun i => |x i|)

lemma abs_le_normInf (x : Fin 5 → ℝ) (i : Fin 5) : |x i| ≤ normInf x :=
  Finset.le_sup' (f := fun i => |x i|) (Finset.mem_univ i)

lemma normInf_nonneg (x : Fin 5 → ℝ) : 0 ≤ normInf x :=
  le_trans (abs_nonneg (x 0)) (abs_le_normInf x 0)

lemma normInf_le_iff {x : Fin 5 → ℝ} {r : ℝ} :
    normInf x ≤ r ↔ ∀ i, |x i| ≤ r := by
  constructor
  · intro h i; exact le_trans (abs_le_normInf x i) h
  · intro h; exact Finset.sup'_le _ _ (fun i _ => h i)

lemma normInf_pos_of_ne_zero {x : Fin 5 → ℝ} (hx : ∃ i, x i ≠ 0) : 0 < normInf x := by
  rcases hx with ⟨i, hi⟩
  exact lt_of_lt_of_le (abs_pos.mpr hi) (abs_le_normInf x i)

lemma abs_monom_le {d s : Nat} (hs : validSlot d s) (x : Fin 5 → ℝ) :
    |monom d s x| ≤ (normInf x) ^ d := by
  have hsum : e0Of s + e1Of s + e2Of s + e3Of s + e4Of d s = d := by
    have := hs.2; simp only [e4Of]; omega
  simp only [monom, abs_mul, abs_pow]
  have h0 : |x 0| ^ e0Of s ≤ (normInf x) ^ e0Of s :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_le_normInf x 0) _
  have h1 : |x 1| ^ e1Of s ≤ (normInf x) ^ e1Of s :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_le_normInf x 1) _
  have h2 : |x 2| ^ e2Of s ≤ (normInf x) ^ e2Of s :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_le_normInf x 2) _
  have h3 : |x 3| ^ e3Of s ≤ (normInf x) ^ e3Of s :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_le_normInf x 3) _
  have h4 : |x 4| ^ e4Of d s ≤ (normInf x) ^ e4Of d s :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_le_normInf x 4) _
  have hnn : 0 ≤ normInf x := normInf_nonneg x
  calc |x 0| ^ e0Of s * |x 1| ^ e1Of s * |x 2| ^ e2Of s * |x 3| ^ e3Of s * |x 4| ^ e4Of d s
      ≤ (normInf x) ^ e0Of s * (normInf x) ^ e1Of s * (normInf x) ^ e2Of s *
        (normInf x) ^ e3Of s * (normInf x) ^ e4Of d s := by
          gcongr
    _ = (normInf x) ^ (e0Of s + e1Of s + e2Of s + e3Of s + e4Of d s) := by
          simp only [pow_add]
    _ = (normInf x) ^ d := by rw [hsum]

private lemma slotList_length_le : ∀ d : Fin 8, (slotList d.val).length ≤ N5 d.val := by
  have hlen : ∀ d, (slotList d).length =
      ((List.range (d + 1)).map fun e0 =>
        ((List.range (d + 1 - e0)).map fun e1 =>
          ((List.range (d + 1 - e0 - e1)).map fun e2 =>
            d + 1 - e0 - e1 - e2).sum).sum).sum := by
    intro d
    simp only [slotList, List.length_flatMap, List.length_map, List.length_range]
  intro d
  rw [hlen d.val]
  fin_cases d <;> decide +kernel

lemma card_validSlot_le (d : Fin 8) :
    ((Finset.range N_SLOTS).filter (fun s => validSlot d.val s)).card ≤ N5 d.val := by
  have hsub : (Finset.range N_SLOTS).filter (fun s => validSlot d.val s) ⊆ (slotList d.val).toFinset := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset] at hs ⊢
    exact (mem_slotList_iff (by omega)).mpr hs.2
  exact le_trans (Finset.card_le_card hsub) (le_trans (List.toFinset_card_le _) (slotList_length_le d))

/-- Exact degree-0..7 array stored as 8 unboxed `Nat` fields for zero-closure kernel speed. -/
structure Deg8 where
  d0 : Nat
  d1 : Nat
  d2 : Nat
  d3 : Nat
  d4 : Nat
  d5 : Nat
  d6 : Nat
  d7 : Nat

@[inline] def Deg8.get (v : Deg8) : Fin 8 → Nat
  | ⟨0, _⟩ => v.d0
  | ⟨1, _⟩ => v.d1
  | ⟨2, _⟩ => v.d2
  | ⟨3, _⟩ => v.d3
  | ⟨4, _⟩ => v.d4
  | ⟨5, _⟩ => v.d5
  | ⟨6, _⟩ => v.d6
  | ⟨7, _⟩ => v.d7

def Deg8.zero : Deg8 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

@[inline] def Deg8.add (a b : Deg8) : Deg8 :=
  ⟨Nat.add a.d0 b.d0, Nat.add a.d1 b.d1, Nat.add a.d2 b.d2, Nat.add a.d3 b.d3,
   Nat.add a.d4 b.d4, Nat.add a.d5 b.d5, Nat.add a.d6 b.d6, Nat.add a.d7 b.d7⟩

@[inline] def Deg8.scaleNat (k : Nat) (a : Deg8) : Deg8 :=
  ⟨Nat.mul k a.d0, Nat.mul k a.d1, Nat.mul k a.d2, Nat.mul k a.d3,
   Nat.mul k a.d4, Nat.mul k a.d5, Nat.mul k a.d6, Nat.mul k a.d7⟩

@[inline] def Deg8.allLe (a : Deg8) (lim : Nat) : Bool :=
  Nat.ble a.d0 lim && Nat.ble a.d1 lim && Nat.ble a.d2 lim && Nat.ble a.d3 lim &&
  Nat.ble a.d4 lim && Nat.ble a.d5 lim && Nat.ble a.d6 lim && Nat.ble a.d7 lim

lemma Deg8.get_add (a b : Deg8) (d : Fin 8) : (a.add b).get d = a.get d + b.get d := by
  fin_cases d <;> rfl

lemma Deg8.get_scaleNat (k : Nat) (a : Deg8) (d : Fin 8) :
    (a.scaleNat k).get d = k * a.get d := by
  fin_cases d <;> rfl

lemma Deg8.allLe_iff {a : Deg8} {lim : Nat} :
    a.allLe lim = true ↔ ∀ d : Fin 8, a.get d ≤ lim := by
  constructor
  · intro h d
    simp only [Deg8.allLe, Bool.and_eq_true, Nat.ble_eq] at h
    fin_cases d <;> simp only [Deg8.get] <;> tauto
  · intro h
    simp only [Deg8.allLe, Bool.and_eq_true, Nat.ble_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩, h 6⟩, h 7⟩

/-- Degree-≤7 polynomial in 5 variables, stored as 8 packed homogeneous SWAR `(pos, neg)` pairs. -/
structure HPoly5 where
  p0 : Nat
  n0 : Nat
  p1 : Nat
  n1 : Nat
  p2 : Nat
  n2 : Nat
  p3 : Nat
  n3 : Nat
  p4 : Nat
  n4 : Nat
  p5 : Nat
  n5 : Nat
  p6 : Nat
  n6 : Nat
  p7 : Nat
  n7 : Nat

@[inline] def HPoly5.pos (h : HPoly5) : Fin 8 → Nat
  | ⟨0, _⟩ => h.p0
  | ⟨1, _⟩ => h.p1
  | ⟨2, _⟩ => h.p2
  | ⟨3, _⟩ => h.p3
  | ⟨4, _⟩ => h.p4
  | ⟨5, _⟩ => h.p5
  | ⟨6, _⟩ => h.p6
  | ⟨7, _⟩ => h.p7

@[inline] def HPoly5.neg (h : HPoly5) : Fin 8 → Nat
  | ⟨0, _⟩ => h.n0
  | ⟨1, _⟩ => h.n1
  | ⟨2, _⟩ => h.n2
  | ⟨3, _⟩ => h.n3
  | ⟨4, _⟩ => h.n4
  | ⟨5, _⟩ => h.n5
  | ⟨6, _⟩ => h.n6
  | ⟨7, _⟩ => h.n7

/-- Support and L1-norm validity invariant for a packed `HPoly5`. -/
structure HPoly5.Valid (h : HPoly5) (m : Deg8) : Prop where
  pos_lt : ∀ d : Fin 8, h.pos d < 2 ^ (N_SLOTS * W)
  neg_lt : ∀ d : Fin 8, h.neg d < 2 ^ (N_SLOTS * W)
  pos_supp : ∀ (d : Fin 8) (s : Nat), slot (h.pos d) s ≠ 0 → validSlot d.val s
  neg_supp : ∀ (d : Fin 8) (s : Nat), slot (h.neg d) s ≠ 0 → validSlot d.val s
  l1_le : ∀ d : Fin 8,
    (∑ s ∈ Finset.range N_SLOTS, (slot (h.pos d) s + slot (h.neg d) s)) ≤ m.get d
  m_le : ∀ d : Fin 8, m.get d ≤ M_LIMIT

lemma HPoly5.Valid.slot_pos_lt_half {h : HPoly5} {m : Deg8} (hv : h.Valid m)
    (d : Fin 8) (s : Nat) (hs : s < N_SLOTS) : slot (h.pos d) s < 2 ^ W1 := by
  have h1 : slot (h.pos d) s ≤ ∑ t ∈ Finset.range N_SLOTS, (slot (h.pos d) t + slot (h.neg d) t) :=
    le_trans (Nat.le_add_right _ _)
      (Finset.single_le_sum (f := fun t => slot (h.pos d) t + slot (h.neg d) t)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
  have h2 := le_trans h1 (le_trans (hv.l1_le d) (hv.m_le d))
  have h3 : M_LIMIT < 2 ^ W1 := by
    rw [M_LIMIT_eq, W1]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
  exact lt_of_le_of_lt h2 h3

lemma HPoly5.Valid.slot_neg_lt_half {h : HPoly5} {m : Deg8} (hv : h.Valid m)
    (d : Fin 8) (s : Nat) (hs : s < N_SLOTS) : slot (h.neg d) s < 2 ^ W1 := by
  have h1 : slot (h.neg d) s ≤ ∑ t ∈ Finset.range N_SLOTS, (slot (h.pos d) t + slot (h.neg d) t) :=
    le_trans (Nat.le_add_left _ _)
      (Finset.single_le_sum (f := fun t => slot (h.pos d) t + slot (h.neg d) t)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
  have h2 := le_trans h1 (le_trans (hv.l1_le d) (hv.m_le d))
  have h3 : M_LIMIT < 2 ^ W1 := by
    rw [M_LIMIT_eq, W1]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
  exact lt_of_le_of_lt h2 h3

end Protect4.HTaylor5

/-! ## Section 3: `HTaylor5` Operations & Algebraic Soundness -/

namespace Protect4.HTaylor5

/-- Ceiling multiplication in scale `2^64`: `⌈a * b / 2^64⌉`. -/
@[inline] def mulCeilS (a b : Nat) : Nat :=
  Nat.shiftRight (Nat.add (Nat.mul a b) (Nat.sub SCALE 1)) B_SHIFT

/-- Ceiling integer division `⌈a / b⌉` (valid for `b > 0`). -/
@[inline] def divCeil (a b : Nat) : Nat :=
  Nat.div (Nat.add a (Nat.sub b 1)) b

/-- Rigorous upper bound on `r^k` in scale `2^64`. -/
def rPowS (r : Nat) : Nat → Nat
  | 0 => SCALE
  | k + 1 => mulCeilS (rPowS r k) r

lemma mulCeilS_spec (a b : Nat) :
    ((a : ℝ) / S_REAL) * ((b : ℝ) / S_REAL) ≤ (mulCeilS a b : ℝ) / S_REAL := by
  have hS : (0 : ℝ) < S_REAL := S_REAL_pos
  have hnat : a * b ≤ mulCeilS a b * SCALE := by
    simp only [mulCeilS, nat_shr_eq, nat_add_eq, nat_mul_eq, nat_sub_eq, SCALE_eq, B_SHIFT]
    set q := 2 ^ 64
    have hpos : 0 < q := Nat.two_pow_pos 64
    have hdm := Nat.div_add_mod (a * b + (q - 1)) q
    have hml := Nat.mod_lt (a * b + (q - 1)) hpos
    have hmul : q * ((a * b + (q - 1)) / q) = ((a * b + (q - 1)) / q) * q := mul_comm _ _
    omega
  have hreal : (a : ℝ) * (b : ℝ) ≤ (mulCeilS a b : ℝ) * S_REAL := by
    rw [← cast_SCALE]; exact_mod_cast hnat
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hS hS) hS]
  nlinarith

lemma divCeil_spec {a b : Nat} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (divCeil a b : ℝ) := by
  have hnat : a ≤ divCeil a b * b := by
    simp only [divCeil, nat_div_eq, nat_add_eq, nat_sub_eq]
    have hdm := Nat.div_add_mod (a + (b - 1)) b
    have hml := Nat.mod_lt (a + (b - 1)) hb
    have hmul : b * ((a + (b - 1)) / b) = ((a + (b - 1)) / b) * b := mul_comm _ _
    omega
  have hreal : (a : ℝ) ≤ (divCeil a b : ℝ) * (b : ℝ) := by exact_mod_cast hnat
  have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rwa [div_le_iff₀ hb']

lemma rPowS_spec {r : Nat} {r_real : ℝ} (h0 : 0 ≤ r_real) (hr : r_real ≤ (r : ℝ) / S_REAL) :
    ∀ k : Nat, r_real ^ k ≤ (rPowS r k : ℝ) / S_REAL := by
  intro k
  induction k with
  | zero =>
    rw [pow_zero, rPowS, cast_SCALE, div_self (ne_of_gt S_REAL_pos)]
  | succ k ih =>
    rw [pow_succ, rPowS]
    calc r_real ^ k * r_real
        ≤ ((rPowS r k : ℝ) / S_REAL) * ((r : ℝ) / S_REAL) :=
          mul_le_mul ih hr h0 (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le)
      _ ≤ (mulCeilS (rPowS r k) r : ℝ) / S_REAL := mulCeilS_spec _ _

/-- If `x < 2^(2 * N_SLOTS * W)` and all slots `s ≥ N_SLOTS` vanish, then `x < 2^(N_SLOTS * W)`. -/
lemma lt_of_slot_eq_zero_ge {x : Nat} (hx : x < 2 ^ ((2 * N_SLOTS) * W))
    (h0 : ∀ s, N_SLOTS ≤ s → slot x s = 0) : x < 2 ^ (N_SLOTS * W) := by
  have heq : x = ∑ s ∈ Finset.range N_SLOTS, slot x s * (2 ^ W) ^ s := by
    conv_lhs => rw [← sum_slot_eq (2 * N_SLOTS) x hx]
    rw [two_mul, Finset.sum_range_add]
    have htail : ∑ s ∈ Finset.range N_SLOTS, slot x (N_SLOTS + s) * (2 ^ W) ^ (N_SLOTS + s) = 0 :=
      Finset.sum_eq_zero fun s _ => by rw [h0 (N_SLOTS + s) (Nat.le_add_right _ _), zero_mul]
    rw [htail, add_zero]
  rw [heq]
  exact (slot_sum_base_lt N_SLOTS (slot x) (fun s _ => slot_lt x s)).1

/-- Packed `(pos, neg)` multiplication of two homogeneous components. -/
@[inline] def mulPair (ap an bp bn : Nat) : Nat × Nat :=
  (Nat.add (Nat.mul ap bp) (Nat.mul an bn),
   Nat.add (Nat.mul ap bn) (Nat.mul an bp))

@[inline] def addPair (a b : Nat × Nat) : Nat × Nat :=
  (Nat.add a.1 b.1, Nat.add a.2 b.2)

/-- Helper: fiberwise diagonal sum over `range n ×ˢ range n` when all nonzero products have `i + j < n`. -/
private lemma sum_product_diag (n : Nat) (f g : Nat → Nat)
    (hdiag : ∀ i j, f i ≠ 0 → g j ≠ 0 → i + j < n) :
    (∑ s ∈ Finset.range n, ∑ i ∈ Finset.range (s + 1), f i * g (s - i)) =
    (∑ i ∈ Finset.range n, f i) * (∑ j ∈ Finset.range n, g j) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  symm
  have hsub : ∑ p ∈ Finset.range n ×ˢ Finset.range n, f p.1 * g p.2 =
      ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 < n),
        f p.1 * g p.2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnp => ?_
    by_cases h1 : f p.1 = 0
    · simp [h1]
    · by_cases h2 : g p.2 = 0
      · simp [h2]
      · exact absurd (Finset.mem_filter.mpr ⟨hp, hdiag p.1 p.2 h1 h2⟩) hnp
  rw [hsub]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Nat × Nat => p.1 + p.2)
    (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs_lt : s < n := Finset.mem_range.mp hs
  symm
  refine Finset.sum_bij (fun i _ => (i, s - i)) ?_ ?_ ?_ ?_
  · intro i hi
    have hi_le : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  · intro i₁ _ i₂ _ h; exact congrArg Prod.fst h
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    refine ⟨p.1, Finset.mem_range.mpr (by omega), ?_⟩
    exact Prod.ext rfl (by omega)
  · intro i _; rfl

/-- Helper: if `x` is valid on degree `d1` and `y` on `d2` (`d1 + d2 ≤ 7`) with L1 product `< 2^W`,
    their `Nat` product `x * y` stays `< 2^(N_SLOTS * W)`, is supported on `validSlot (d1 + d2)`,
    has exact convolution slots, and has L1 sum equal to the product of L1 sums. -/
lemma mulNat_homog_spec {d1 d2 x y : Nat} (hd : d1 + d2 ≤ 7)
    (hx_lt : x < 2 ^ (N_SLOTS * W)) (hy_lt : y < 2 ^ (N_SLOTS * W))
    (hx_supp : ∀ s, slot x s ≠ 0 → validSlot d1 s)
    (hy_supp : ∀ s, slot y s ≠ 0 → validSlot d2 s)
    (hsum : (∑ i ∈ Finset.range N_SLOTS, slot x i) *
            (∑ j ∈ Finset.range N_SLOTS, slot y j) < 2 ^ W) :
    x * y < 2 ^ (N_SLOTS * W) ∧
    (∀ s, slot (x * y) s ≠ 0 → validSlot (d1 + d2) s) ∧
    (∀ s, slot (x * y) s = ∑ i ∈ Finset.range (s + 1), slot x i * slot y (s - i)) ∧
    (∑ s ∈ Finset.range N_SLOTS, slot (x * y) s) =
      (∑ i ∈ Finset.range N_SLOTS, slot x i) * (∑ j ∈ Finset.range N_SLOTS, slot y j) := by
  obtain ⟨h2lt, hconv⟩ := slot_mul_of_sum_lt hx_lt hy_lt hsum
  have hsupp : ∀ s, slot (x * y) s ≠ 0 → validSlot (d1 + d2) s := by
    intro s hs
    rw [hconv s] at hs
    obtain ⟨i, hi_mem, hi_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
    have hx_i : slot x i ≠ 0 := left_ne_zero_of_mul hi_nz
    have hy_j : slot y (s - i) ≠ 0 := right_ne_zero_of_mul hi_nz
    have hi_le : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
    have hv := (validSlot_add hd (hx_supp i hx_i) (hy_supp (s - i) hy_j)).1
    rwa [Nat.add_sub_of_le hi_le] at hv
  have h1lt : x * y < 2 ^ (N_SLOTS * W) := by
    refine lt_of_slot_eq_zero_ge h2lt fun s hs => ?_
    by_contra hne
    have hv := hsupp s hne
    have := hv.1
    omega
  have hl1 : (∑ s ∈ Finset.range N_SLOTS, slot (x * y) s) =
      (∑ i ∈ Finset.range N_SLOTS, slot x i) * (∑ j ∈ Finset.range N_SLOTS, slot y j) := by
    simp_rw [hconv]
    exact sum_product_diag N_SLOTS (slot x) (slot y) fun i j hi hj =>
      (validSlot_add hd (hx_supp i hi) (hy_supp j hj)).1.1
  exact ⟨h1lt, hsupp, hconv, hl1⟩

/-- Specification of `mulPair` on two homogeneous degree components with `d1 + d2 ≤ 7`. -/
lemma mulPair_spec {d1 d2 ap an bp bn m1 m2 : Nat} (hd : d1 + d2 ≤ 7)
    (hap_lt : ap < 2 ^ (N_SLOTS * W)) (han_lt : an < 2 ^ (N_SLOTS * W))
    (hbp_lt : bp < 2 ^ (N_SLOTS * W)) (hbn_lt : bn < 2 ^ (N_SLOTS * W))
    (hap_s : ∀ s, slot ap s ≠ 0 → validSlot d1 s)
    (han_s : ∀ s, slot an s ≠ 0 → validSlot d1 s)
    (hbp_s : ∀ s, slot bp s ≠ 0 → validSlot d2 s)
    (hbn_s : ∀ s, slot bn s ≠ 0 → validSlot d2 s)
    (hm1 : (∑ s ∈ Finset.range N_SLOTS, (slot ap s + slot an s)) ≤ m1)
    (hm2 : (∑ s ∈ Finset.range N_SLOTS, (slot bp s + slot bn s)) ≤ m2)
    (hprod : m1 * m2 < 2 ^ W) :
    (mulPair ap an bp bn).1 < 2 ^ (N_SLOTS * W) ∧
    (mulPair ap an bp bn).2 < 2 ^ (N_SLOTS * W) ∧
    (∀ s, slot (mulPair ap an bp bn).1 s ≠ 0 → validSlot (d1 + d2) s) ∧
    (∀ s, slot (mulPair ap an bp bn).2 s ≠ 0 → validSlot (d1 + d2) s) ∧
    (∑ s ∈ Finset.range N_SLOTS,
      (slot (mulPair ap an bp bn).1 s + slot (mulPair ap an bp bn).2 s)) ≤ m1 * m2 ∧
    (∀ s, ((slot (mulPair ap an bp bn).1 s : ℝ) - (slot (mulPair ap an bp bn).2 s : ℝ)) =
      ∑ i ∈ Finset.range (s + 1),
        ((slot ap i : ℝ) - (slot an i : ℝ)) *
        ((slot bp (s - i) : ℝ) - (slot bn (s - i) : ℝ))) := by
  set Sap := ∑ i ∈ Finset.range N_SLOTS, slot ap i
  set San := ∑ i ∈ Finset.range N_SLOTS, slot an i
  set Sbp := ∑ j ∈ Finset.range N_SLOTS, slot bp j
  set Sbn := ∑ j ∈ Finset.range N_SLOTS, slot bn j
  have h1 : Sap + San ≤ m1 := by
    dsimp only [Sap, San]; rw [← Finset.sum_add_distrib]; exact hm1
  have h2 : Sbp + Sbn ≤ m2 := by
    dsimp only [Sbp, Sbn]; rw [← Finset.sum_add_distrib]; exact hm2
  have hpp := mulNat_homog_spec hd hap_lt hbp_lt hap_s hbp_s
    (lt_of_le_of_lt (Nat.mul_le_mul (le_trans (Nat.le_add_right _ _) h1) (le_trans (Nat.le_add_right _ _) h2)) hprod)
  have hnn := mulNat_homog_spec hd han_lt hbn_lt han_s hbn_s
    (lt_of_le_of_lt (Nat.mul_le_mul (le_trans (Nat.le_add_left _ _) h1) (le_trans (Nat.le_add_left _ _) h2)) hprod)
  have hpn := mulNat_homog_spec hd hap_lt hbn_lt hap_s hbn_s
    (lt_of_le_of_lt (Nat.mul_le_mul (le_trans (Nat.le_add_right _ _) h1) (le_trans (Nat.le_add_left _ _) h2)) hprod)
  have hnp := mulNat_homog_spec hd han_lt hbp_lt han_s hbp_s
    (lt_of_le_of_lt (Nat.mul_le_mul (le_trans (Nat.le_add_left _ _) h1) (le_trans (Nat.le_add_right _ _) h2)) hprod)
  have hbound_pos : ∀ s < N_SLOTS, slot (ap * bp) s + slot (an * bn) s < 2 ^ W := by
    intro s hs
    have ha : slot (ap * bp) s ≤ Sap * Sbp := by
      rw [← hpp.2.2.2]
      exact Finset.single_le_sum (f := slot (ap * bp)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
    have hb : slot (an * bn) s ≤ San * Sbn := by
      rw [← hnn.2.2.2]
      exact Finset.single_le_sum (f := slot (an * bn)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
    calc slot (ap * bp) s + slot (an * bn) s
        ≤ Sap * Sbp + San * Sbn := Nat.add_le_add ha hb
      _ ≤ (Sap + San) * (Sbp + Sbn) := by nlinarith
      _ ≤ m1 * m2 := Nat.mul_le_mul h1 h2
      _ < 2 ^ W := hprod
  have hbound_neg : ∀ s < N_SLOTS, slot (ap * bn) s + slot (an * bp) s < 2 ^ W := by
    intro s hs
    have ha : slot (ap * bn) s ≤ Sap * Sbn := by
      rw [← hpn.2.2.2]
      exact Finset.single_le_sum (f := slot (ap * bn)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
    have hb : slot (an * bp) s ≤ San * Sbp := by
      rw [← hnp.2.2.2]
      exact Finset.single_le_sum (f := slot (an * bp)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
    calc slot (ap * bn) s + slot (an * bp) s
        ≤ Sap * Sbn + San * Sbp := Nat.add_le_add ha hb
      _ ≤ (Sap + San) * (Sbp + Sbn) := by nlinarith
      _ ≤ m1 * m2 := Nat.mul_le_mul h1 h2
      _ < 2 ^ W := hprod
  have hadd_p := add_lt_of_slot_add_lt hpp.1 hnn.1 hbound_pos
  have hadd_n := add_lt_of_slot_add_lt hpn.1 hnp.1 hbound_neg
  simp only [mulPair, nat_add_eq, nat_mul_eq]
  refine ⟨hadd_p.1, hadd_n.1, ?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [hadd_p.2 s] at hs
    by_cases h0 : slot (ap * bp) s = 0
    · rw [h0, zero_add] at hs; exact hnn.2.1 s hs
    · exact hpp.2.1 s h0
  · intro s hs
    rw [hadd_n.2 s] at hs
    by_cases h0 : slot (ap * bn) s = 0
    · rw [h0, zero_add] at hs; exact hnp.2.1 s hs
    · exact hpn.2.1 s h0
  · simp_rw [hadd_p.2, hadd_n.2]
    have hsplit : ∑ s ∈ Finset.range N_SLOTS,
        (slot (ap * bp) s + slot (an * bn) s + (slot (ap * bn) s + slot (an * bp) s))
        = (∑ s ∈ Finset.range N_SLOTS, slot (ap * bp) s) +
          (∑ s ∈ Finset.range N_SLOTS, slot (an * bn) s) +
          ((∑ s ∈ Finset.range N_SLOTS, slot (ap * bn) s) +
           (∑ s ∈ Finset.range N_SLOTS, slot (an * bp) s)) := by
      simp only [Finset.sum_add_distrib]
    rw [hsplit, hpp.2.2.2, hnn.2.2.2, hpn.2.2.2, hnp.2.2.2]
    have heq : Sap * Sbp + San * Sbn + (Sap * Sbn + San * Sbp) = (Sap + San) * (Sbp + Sbn) := by ring
    change Sap * Sbp + San * Sbn + (Sap * Sbn + San * Sbp) ≤ m1 * m2
    rw [heq]; exact Nat.mul_le_mul h1 h2
  · intro s
    rw [hadd_p.2 s, hadd_n.2 s, hpp.2.2.1 s, hnn.2.2.1 s, hpn.2.2.1 s, hnp.2.2.1 s]
    push_cast
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring

/-- Specification of `addPair` on two accumulated homogeneous pairs. -/
lemma addPair_spec {d p1 n1 p2 n2 L1 L2 : Nat}
    (hp1 : p1 < 2 ^ (N_SLOTS * W)) (hn1 : n1 < 2 ^ (N_SLOTS * W))
    (hp2 : p2 < 2 ^ (N_SLOTS * W)) (hn2 : n2 < 2 ^ (N_SLOTS * W))
    (hp1_s : ∀ s, slot p1 s ≠ 0 → validSlot d s)
    (hn1_s : ∀ s, slot n1 s ≠ 0 → validSlot d s)
    (hp2_s : ∀ s, slot p2 s ≠ 0 → validSlot d s)
    (hn2_s : ∀ s, slot n2 s ≠ 0 → validSlot d s)
    (hl1 : (∑ s ∈ Finset.range N_SLOTS, (slot p1 s + slot n1 s)) ≤ L1)
    (hl2 : (∑ s ∈ Finset.range N_SLOTS, (slot p2 s + slot n2 s)) ≤ L2)
    (hsum : L1 + L2 < 2 ^ W) :
    (addPair (p1, n1) (p2, n2)).1 < 2 ^ (N_SLOTS * W) ∧
    (addPair (p1, n1) (p2, n2)).2 < 2 ^ (N_SLOTS * W) ∧
    (∀ s, slot (addPair (p1, n1) (p2, n2)).1 s ≠ 0 → validSlot d s) ∧
    (∀ s, slot (addPair (p1, n1) (p2, n2)).2 s ≠ 0 → validSlot d s) ∧
    (∑ s ∈ Finset.range N_SLOTS,
      (slot (addPair (p1, n1) (p2, n2)).1 s + slot (addPair (p1, n1) (p2, n2)).2 s)) ≤ L1 + L2 ∧
    (∀ s, ((slot (addPair (p1, n1) (p2, n2)).1 s : ℝ) - (slot (addPair (p1, n1) (p2, n2)).2 s : ℝ)) =
      ((slot p1 s : ℝ) - (slot n1 s : ℝ)) + ((slot p2 s : ℝ) - (slot n2 s : ℝ))) := by
  have hbp : ∀ s < N_SLOTS, slot p1 s + slot p2 s < 2 ^ W := by
    intro s hs
    have h1 := le_trans (Nat.le_add_right _ _)
      (Finset.single_le_sum (f := fun t => slot p1 t + slot n1 t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
    have h2 := le_trans (Nat.le_add_right _ _)
      (Finset.single_le_sum (f := fun t => slot p2 t + slot n2 t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
    omega
  have hbn : ∀ s < N_SLOTS, slot n1 s + slot n2 s < 2 ^ W := by
    intro s hs
    have h1 := le_trans (Nat.le_add_left _ _)
      (Finset.single_le_sum (f := fun t => slot p1 t + slot n1 t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
    have h2 := le_trans (Nat.le_add_left _ _)
      (Finset.single_le_sum (f := fun t => slot p2 t + slot n2 t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
    omega
  have hap := add_lt_of_slot_add_lt hp1 hp2 hbp
  have han := add_lt_of_slot_add_lt hn1 hn2 hbn
  simp only [addPair, nat_add_eq]
  refine ⟨hap.1, han.1, ?_, ?_, ?_, ?_⟩
  · intro s hs; rw [hap.2 s] at hs
    by_cases h0 : slot p1 s = 0
    · rw [h0, zero_add] at hs; exact hp2_s s hs
    · exact hp1_s s h0
  · intro s hs; rw [han.2 s] at hs
    by_cases h0 : slot n1 s = 0
    · rw [h0, zero_add] at hs; exact hn2_s s hs
    · exact hn1_s s h0
  · simp_rw [hap.2, han.2]
    have hre : ∑ s ∈ Finset.range N_SLOTS, (slot p1 s + slot p2 s + (slot n1 s + slot n2 s))
        = (∑ s ∈ Finset.range N_SLOTS, (slot p1 s + slot n1 s)) +
          (∑ s ∈ Finset.range N_SLOTS, (slot p2 s + slot n2 s)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hre]; omega
  · intro s; rw [hap.2 s, han.2 s]; push_cast; ring

/-- Real truncation error of `cancelAndShift` is at most `1 / S_REAL` per slot. -/
lemma cancelAndShift_real_err {p n : Nat}
    (hp : p < 2 ^ (N_SLOTS * W)) (hn : n < 2 ^ (N_SLOTS * W))
    (hp_lt : ∀ s < N_SLOTS, slot p s < 2 ^ W1)
    (hn_lt : ∀ s < N_SLOTS, slot n s < 2 ^ W1) (s : Nat) :
    |((slot p s : ℝ) - (slot n s : ℝ)) / (S_REAL * S_REAL) -
     ((slot (cancelAndShift p n).1 s : ℝ) - (slot (cancelAndShift p n).2 s : ℝ)) / S_REAL|
      ≤ 1 / S_REAL := by
  obtain ⟨_, _, hcs1, hcs2⟩ := cancelAndShift_spec hp hn hp_lt hn_lt
  rw [hcs1 s, hcs2 s]
  set u := slot p s; set v := slot n s
  have hS : (0 : ℝ) < S_REAL := S_REAL_pos
  have hB : ((2 ^ B_SHIFT : Nat) : ℝ) = S_REAL := by
    rw [S_REAL_eq_two_pow, B_SHIFT]; exact Nat.cast_pow 2 64
  by_cases hle : v ≤ u
  · have hv0 : v - u = 0 := Nat.sub_eq_zero_of_le hle
    rw [hv0, Nat.zero_div, Nat.cast_zero, sub_zero]
    have hdm : ((u - v : Nat) : ℝ) = ((u - v) / 2 ^ B_SHIFT : Nat) * S_REAL + ((u - v) % 2 ^ B_SHIFT : Nat) := by
      have := (Nat.div_add_mod (u - v) (2 ^ B_SHIFT)).symm
      have hcast : ((u - v : Nat) : ℝ) = ((2 ^ B_SHIFT : Nat) : ℝ) * (((u - v) / 2 ^ B_SHIFT : Nat) : ℝ) +
          (((u - v) % 2 ^ B_SHIFT : Nat) : ℝ) := by exact_mod_cast this
      rw [hcast, hB]; ring
    have hsub : (u : ℝ) - (v : ℝ) = ((u - v : Nat) : ℝ) := by rw [Nat.cast_sub hle]
    have hmod_lt : (((u - v) % 2 ^ B_SHIFT : Nat) : ℝ) ≤ S_REAL := by
      have hm := le_of_lt (Nat.mod_lt (u - v) (Nat.two_pow_pos B_SHIFT))
      have : (((u - v) % 2 ^ B_SHIFT : Nat) : ℝ) ≤ ((2 ^ B_SHIFT : Nat) : ℝ) := by exact_mod_cast hm
      rwa [hB] at this
    rw [hsub, hdm]
    have hsimp : (((u - v) / 2 ^ B_SHIFT : Nat) * S_REAL + ((u - v) % 2 ^ B_SHIFT : Nat)) / (S_REAL * S_REAL) -
        (((u - v) / 2 ^ B_SHIFT : Nat) : ℝ) / S_REAL =
        (((u - v) % 2 ^ B_SHIFT : Nat) : ℝ) / (S_REAL * S_REAL) := by
      field_simp [ne_of_gt hS]; ring
    rw [hsimp, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_pos hS hS).le)]
    rw [div_le_div_iff₀ (mul_pos hS hS) hS, one_mul]
    exact mul_le_mul_of_nonneg_right hmod_lt hS.le
  · have hle' : u ≤ v := Nat.le_of_not_le hle
    have hu0 : u - v = 0 := Nat.sub_eq_zero_of_le hle'
    rw [hu0, Nat.zero_div, Nat.cast_zero, zero_sub]
    have hdm : ((v - u : Nat) : ℝ) = ((v - u) / 2 ^ B_SHIFT : Nat) * S_REAL + ((v - u) % 2 ^ B_SHIFT : Nat) := by
      have := (Nat.div_add_mod (v - u) (2 ^ B_SHIFT)).symm
      have hcast : ((v - u : Nat) : ℝ) = ((2 ^ B_SHIFT : Nat) : ℝ) * (((v - u) / 2 ^ B_SHIFT : Nat) : ℝ) +
          (((v - u) % 2 ^ B_SHIFT : Nat) : ℝ) := by exact_mod_cast this
      rw [hcast, hB]; ring
    have hsub : (u : ℝ) - (v : ℝ) = -((v - u : Nat) : ℝ) := by rw [Nat.cast_sub hle']; ring
    have hmod_lt : (((v - u) % 2 ^ B_SHIFT : Nat) : ℝ) ≤ S_REAL := by
      have hm := le_of_lt (Nat.mod_lt (v - u) (Nat.two_pow_pos B_SHIFT))
      have : (((v - u) % 2 ^ B_SHIFT : Nat) : ℝ) ≤ ((2 ^ B_SHIFT : Nat) : ℝ) := by exact_mod_cast hm
      rwa [hB] at this
    rw [hsub, hdm]
    have hsimp : -(((v - u) / 2 ^ B_SHIFT : Nat) * S_REAL + ((v - u) % 2 ^ B_SHIFT : Nat)) / (S_REAL * S_REAL) -
        -(((v - u) / 2 ^ B_SHIFT : Nat) : ℝ) / S_REAL =
        -((((v - u) % 2 ^ B_SHIFT : Nat) : ℝ) / (S_REAL * S_REAL)) := by
      field_simp [ne_of_gt hS]; ring
    rw [hsimp, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_pos hS hS).le)]
    rw [div_le_div_iff₀ (mul_pos hS hS) hS, one_mul]
    exact mul_le_mul_of_nonneg_right hmod_lt hS.le

end Protect4.HTaylor5

namespace Protect4

/-- The core 5-variable degree-7 homogeneous-remainder Taylor model (`HTaylor<5, 7>`). -/
structure HTaylor5 where
  poly : HTaylor5.HPoly5
  m    : HTaylor5.Deg8
  rad  : HTaylor5.Deg8
  R    : Nat
  r    : Nat
  ok   : Bool

end Protect4

namespace Protect4.HTaylor5

/-- Real midpoint value of degree `d`, slot `s` of an `HTaylor5`. -/
noncomputable def signedSlot (t : HTaylor5) (d : Fin 8) (s : Nat) : ℝ :=
  ((slot (t.poly.pos d) s : ℝ) - (slot (t.poly.neg d) s : ℝ)) / S_REAL

/-- Soundness invariant with an explicit real polynomial `a : Fin 8 → Nat → ℝ`. -/
structure SoundWith (t : HTaylor5) (r_real : ℝ) (f : (Fin 5 → ℝ) → ℝ)
    (a : Fin 8 → Nat → ℝ) : Prop where
  ok_true : t.ok = true
  r_nonneg : 0 ≤ r_real
  r_bound : r_real ≤ (t.r : ℝ) / S_REAL
  valid : t.poly.Valid t.m
  a_supp : ∀ (d : Fin 8) (s : Nat), ¬ validSlot d.val s → a d s = 0
  coeff_bound : ∀ (d : Fin 8) (s : Nat), validSlot d.val s →
    |a d s - signedSlot t d s| ≤ (t.rad.get d : ℝ) / S_REAL
  rem_bound : ∀ x : Fin 5 → ℝ, (∀ i, |x i| ≤ r_real) →
    |f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
      ≤ (t.R : ℝ) / S_REAL * (normInf x) ^ 8

/-- Existential soundness: `t` rigorously encloses `f` on `[-r_real, r_real]^5`. -/
def Sound (t : HTaylor5) (r_real : ℝ) (f : (Fin 5 → ℝ) → ℝ) : Prop :=
  ∃ a, SoundWith t r_real f a

/-- Exact L1 upper bound on the true degree-`d` polynomial coefficients `∑ |a d s|` (scaled by `2^64`). -/
@[inline] def degL1Upper (t : HTaylor5) (d : Fin 8) : Nat :=
  Nat.add (t.m.get d) (Nat.mul (N5 d.val) (t.rad.get d))

lemma SoundWith.sum_abs_a_le {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    {a : Fin 8 → Nat → ℝ} (hs : SoundWith t r_real f a) (d : Fin 8) :
    (∑ s ∈ Finset.range N_SLOTS, |a d s|) ≤ (degL1Upper t d : ℝ) / S_REAL := by
  have hsplit : ∑ s ∈ Finset.range N_SLOTS, |a d s| =
      ∑ s ∈ (Finset.range N_SLOTS).filter (fun s => validSlot d.val s), |a d s| := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun s hs_mem hns => ?_
    simp only [Finset.mem_filter, not_and] at hns
    rw [hs.a_supp d s (hns hs_mem), abs_zero]
  rw [hsplit]
  have h1 : ∑ s ∈ (Finset.range N_SLOTS).filter (fun s => validSlot d.val s), |a d s|
      ≤ ∑ s ∈ (Finset.range N_SLOTS).filter (fun s => validSlot d.val s),
          (|signedSlot t d s| + (t.rad.get d : ℝ) / S_REAL) := by
    refine Finset.sum_le_sum fun s hsm => ?_
    have hv := (Finset.mem_filter.mp hsm).2
    have hcb := hs.coeff_bound d s hv
    have := abs_sub_abs_le_abs_sub (a d s) (signedSlot t d s)
    linarith
  have h2 : ∑ s ∈ (Finset.range N_SLOTS).filter (fun s => validSlot d.val s), |signedSlot t d s|
      ≤ (t.m.get d : ℝ) / S_REAL := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => abs_nonneg _)) ?_
    have hpt : ∀ s, |signedSlot t d s| ≤ ((slot (t.poly.pos d) s : ℝ) + (slot (t.poly.neg d) s : ℝ)) / S_REAL := by
      intro s
      rw [signedSlot, abs_div, abs_of_pos S_REAL_pos]
      refine div_le_div_of_nonneg_right ?_ S_REAL_pos.le
      calc |(slot (t.poly.pos d) s : ℝ) - (slot (t.poly.neg d) s : ℝ)|
          ≤ |(slot (t.poly.pos d) s : ℝ)| + |(slot (t.poly.neg d) s : ℝ)| := abs_sub _ _
        _ = (slot (t.poly.pos d) s : ℝ) + (slot (t.poly.neg d) s : ℝ) := by
            rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    calc ∑ s ∈ Finset.range N_SLOTS, |signedSlot t d s|
        ≤ ∑ s ∈ Finset.range N_SLOTS,
            ((slot (t.poly.pos d) s : ℝ) + (slot (t.poly.neg d) s : ℝ)) / S_REAL :=
          Finset.sum_le_sum fun s _ => hpt s
      _ = (∑ s ∈ Finset.range N_SLOTS, ((slot (t.poly.pos d) s : ℝ) + (slot (t.poly.neg d) s : ℝ))) / S_REAL := by
          rw [Finset.sum_div]
      _ ≤ (t.m.get d : ℝ) / S_REAL :=
          div_le_div_of_nonneg_right (by exact_mod_cast hs.valid.l1_le d) S_REAL_pos.le
  have h3 : ∑ s ∈ (Finset.range N_SLOTS).filter (fun s => validSlot d.val s), ((t.rad.get d : ℝ) / S_REAL)
      ≤ ((N5 d.val : ℝ) * (t.rad.get d : ℝ)) / S_REAL := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc']
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast card_validSlot_le d) (Nat.cast_nonneg _))
      S_REAL_pos.le
  rw [Finset.sum_add_distrib] at h1
  calc ∑ s ∈ (Finset.range N_SLOTS).filter (fun s => validSlot d.val s), |a d s|
      ≤ (t.m.get d : ℝ) / S_REAL + ((N5 d.val : ℝ) * (t.rad.get d : ℝ)) / S_REAL := by linarith
    _ = (degL1Upper t d : ℝ) / S_REAL := by
        simp only [degL1Upper, nat_add_eq, nat_mul_eq]; push_cast; ring

/-- Homogeneous degree-`d` polynomial evaluation bounded by `degL1Upper t d / S * ‖x‖_∞^d`. -/
lemma SoundWith.abs_deg_le {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    {a : Fin 8 → Nat → ℝ} (hs : SoundWith t r_real f a) (d : Fin 8) (x : Fin 5 → ℝ) :
    |∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
      ≤ (degL1Upper t d : ℝ) / S_REAL * (normInf x) ^ d.val := by
  have h1 : |∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
      ≤ ∑ s ∈ Finset.range N_SLOTS, |a d s| * (normInf x) ^ d.val := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun s _ => ?_)
    rw [abs_mul]
    by_cases hv : validSlot d.val s
    · exact mul_le_mul_of_nonneg_left (abs_monom_le hv x) (abs_nonneg _)
    · rw [hs.a_supp d s hv, abs_zero, zero_mul, zero_mul]
  rw [← Finset.sum_mul] at h1
  exact le_trans h1 (mul_le_mul_of_nonneg_right (hs.sum_abs_a_le d) (pow_nonneg (normInf_nonneg x) _))

/-- Upper bound on `|P(x)|` over `[-r, r]^5` in scale `2^64`. -/
def polyAbsBound (t : HTaylor5) : Nat :=
  Nat.add (degL1Upper t 0)
    (Nat.add (mulCeilS (degL1Upper t 1) (rPowS t.r 1))
      (Nat.add (mulCeilS (degL1Upper t 2) (rPowS t.r 2))
        (Nat.add (mulCeilS (degL1Upper t 3) (rPowS t.r 3))
          (Nat.add (mulCeilS (degL1Upper t 4) (rPowS t.r 4))
            (Nat.add (mulCeilS (degL1Upper t 5) (rPowS t.r 5))
              (Nat.add (mulCeilS (degL1Upper t 6) (rPowS t.r 6))
                (mulCeilS (degL1Upper t 7) (rPowS t.r 7))))))))

lemma SoundWith.abs_poly_le {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    {a : Fin 8 → Nat → ℝ} (hs : SoundWith t r_real f a)
    {x : Fin 5 → ℝ} (hx : ∀ i, |x i| ≤ r_real) :
    |∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
      ≤ (polyAbsBound t : ℝ) / S_REAL := by
  have hnx : normInf x ≤ r_real := normInf_le_iff.mpr hx
  have hterm : ∀ d : Fin 8,
      |∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
        ≤ (mulCeilS (degL1Upper t d) (rPowS t.r d.val) : ℝ) / S_REAL := by
    intro d
    have hnn : (0 : ℝ) ≤ (degL1Upper t d : ℝ) / S_REAL := div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le
    calc |∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
        ≤ (degL1Upper t d : ℝ) / S_REAL * (normInf x) ^ d.val := hs.abs_deg_le d x
      _ ≤ (degL1Upper t d : ℝ) / S_REAL * r_real ^ d.val :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (normInf_nonneg x) hnx _) hnn
      _ ≤ (degL1Upper t d : ℝ) / S_REAL * ((rPowS t.r d.val : ℝ) / S_REAL) :=
          mul_le_mul_of_nonneg_left (rPowS_spec hs.r_nonneg hs.r_bound d.val) hnn
      _ ≤ (mulCeilS (degL1Upper t d) (rPowS t.r d.val) : ℝ) / S_REAL := mulCeilS_spec _ _
  have h0 : |∑ s ∈ Finset.range N_SLOTS, a 0 s * monom 0 s x| ≤ (degL1Upper t 0 : ℝ) / S_REAL := by
    simpa using hs.abs_deg_le 0 x
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  rw [Fin.sum_univ_eight]
  simp only [polyAbsBound, nat_add_eq]
  push_cast
  simp only [add_div]
  have h1 : |∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x| ≤ (mulCeilS (degL1Upper t 1) (rPowS t.r 1) : ℝ) / S_REAL := hterm 1
  have h2 : |∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x| ≤ (mulCeilS (degL1Upper t 2) (rPowS t.r 2) : ℝ) / S_REAL := hterm 2
  have h3 : |∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x| ≤ (mulCeilS (degL1Upper t 3) (rPowS t.r 3) : ℝ) / S_REAL := hterm 3
  have h4 : |∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x| ≤ (mulCeilS (degL1Upper t 4) (rPowS t.r 4) : ℝ) / S_REAL := hterm 4
  have h5 : |∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x| ≤ (mulCeilS (degL1Upper t 5) (rPowS t.r 5) : ℝ) / S_REAL := hterm 5
  have h6 : |∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x| ≤ (mulCeilS (degL1Upper t 6) (rPowS t.r 6) : ℝ) / S_REAL := hterm 6
  have h7 : |∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x| ≤ (mulCeilS (degL1Upper t 7) (rPowS t.r 7) : ℝ) / S_REAL := hterm 7
  change |∑ s ∈ Finset.range N_SLOTS, a 0 s * monom 0 s x| +
    |∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x| +
    |∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x| +
    |∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x| +
    |∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x| +
    |∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x| +
    |∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x| +
    |∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x| ≤ _
  linarith

/-- Radius around the constant midpoint `signedSlot t 0 0` enclosing `f(x)` on `[-r, r]^5`. -/
def evalRad (t : HTaylor5) : Nat :=
  Nat.add t.rad.d0
    (Nat.add (mulCeilS (degL1Upper t 1) (rPowS t.r 1))
      (Nat.add (mulCeilS (degL1Upper t 2) (rPowS t.r 2))
        (Nat.add (mulCeilS (degL1Upper t 3) (rPowS t.r 3))
          (Nat.add (mulCeilS (degL1Upper t 4) (rPowS t.r 4))
            (Nat.add (mulCeilS (degL1Upper t 5) (rPowS t.r 5))
              (Nat.add (mulCeilS (degL1Upper t 6) (rPowS t.r 6))
                (Nat.add (mulCeilS (degL1Upper t 7) (rPowS t.r 7))
                  (mulCeilS t.R (rPowS t.r 8)))))))))

private lemma sum_fin8_val (g : Fin 8 → Nat → ℝ) :
    (∑ d : Fin 8, g d d.val) =
      g 0 0 + g 1 1 + g 2 2 + g 3 3 + g 4 4 + g 5 5 + g 6 6 + g 7 7 := by
  rw [Fin.sum_univ_eight]; rfl

/-- Triangle inequality over a list: `|l.sum| ≤ (l.map abs).sum`. -/
private theorem abs_list_sum_le (l : List ℝ) : |l.sum| ≤ (l.map abs).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    calc |a + t.sum| ≤ |a| + |t.sum| := abs_add_le a t.sum
      _ ≤ |a| + (t.map abs).sum := add_le_add (le_refl |a|) ih
      _ = ((a :: t).map abs).sum := by simp

set_option maxRecDepth 8192 in
lemma Sound.evalBound {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    (hs0 : Sound t r_real f) {x : Fin 5 → ℝ} (hx : ∀ i, |x i| ≤ r_real) :
    |f x - signedSlot t 0 0| ≤ (evalRad t : ℝ) / S_REAL := by
  rcases hs0 with ⟨a, hs⟩
  have hnx : normInf x ≤ r_real := normInf_le_iff.mpr hx
  have hm0 : monom 0 0 x = 1 := by
    simp [monom, e0Of, e1Of, e2Of, e3Of, e4Of, nat_div_eq, nat_mod_eq]
  have hdeg0 : ∑ s ∈ Finset.range N_SLOTS, a 0 s * monom 0 s x = a 0 0 := by
    rw [Finset.sum_eq_single 0]
    · rw [hm0, mul_one]
    · intro s _ hs0
      have hnv : ¬ validSlot 0 s := by
        intro hv
        have hr := slot_reconstruct hv.1
        have := hv.2
        simp only [slotIdx, nat_add_eq, nat_mul_eq] at hr
        omega
      rw [hs.a_supp 0 s hnv, zero_mul]
    · intro h; exact absurd (Finset.mem_range.mpr (by decide)) h
  have hv0 : validSlot 0 0 := ⟨by decide, by decide⟩
  have hc0 : |a 0 0 - signedSlot t 0 0| ≤ (t.rad.d0 : ℝ) / S_REAL := hs.coeff_bound 0 0 hv0
  have hRnn : (0 : ℝ) ≤ (t.R : ℝ) / S_REAL := div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le
  have hrem : |f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
      ≤ (mulCeilS t.R (rPowS t.r 8) : ℝ) / S_REAL := by
    calc |f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
        ≤ (t.R : ℝ) / S_REAL * (normInf x) ^ 8 := hs.rem_bound x hx
      _ ≤ (t.R : ℝ) / S_REAL * r_real ^ 8 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (normInf_nonneg x) hnx 8) hRnn
      _ ≤ (t.R : ℝ) / S_REAL * ((rPowS t.r 8 : ℝ) / S_REAL) :=
          mul_le_mul_of_nonneg_left (rPowS_spec hs.r_nonneg hs.r_bound 8) hRnn
      _ ≤ (mulCeilS t.R (rPowS t.r 8) : ℝ) / S_REAL := mulCeilS_spec _ _
  have hterm : ∀ d : Fin 8,
      |∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
        ≤ (mulCeilS (degL1Upper t d) (rPowS t.r d.val) : ℝ) / S_REAL := by
    intro d
    have hnn : (0 : ℝ) ≤ (degL1Upper t d : ℝ) / S_REAL := div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le
    calc |∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
        ≤ (degL1Upper t d : ℝ) / S_REAL * (normInf x) ^ d.val := hs.abs_deg_le d x
      _ ≤ (degL1Upper t d : ℝ) / S_REAL * r_real ^ d.val :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (normInf_nonneg x) hnx _) hnn
      _ ≤ (degL1Upper t d : ℝ) / S_REAL * ((rPowS t.r d.val : ℝ) / S_REAL) :=
          mul_le_mul_of_nonneg_left (rPowS_spec hs.r_nonneg hs.r_bound d.val) hnn
      _ ≤ (mulCeilS (degL1Upper t d) (rPowS t.r d.val) : ℝ) / S_REAL := mulCeilS_spec _ _
  have heq : f x - signedSlot t 0 0 =
      (f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
      (a 0 0 - signedSlot t 0 0) +
      (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x) +
      (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x) +
      (∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x) +
      (∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x) +
      (∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x) +
      (∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x) +
      (∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x) := by
    have hsum8 : (∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) =
        a 0 0 +
        (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x) +
        (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x) +
        (∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x) +
        (∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x) +
        (∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x) +
        (∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x) +
        (∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x) := by
      rw [sum_fin8_val (fun d k => ∑ s ∈ Finset.range N_SLOTS, a d s * monom k s x), hdeg0]
    rw [hsum8]; ring
  have h1 : |∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x| ≤ (mulCeilS (degL1Upper t 1) (rPowS t.r 1) : ℝ) / S_REAL := hterm 1
  have h2 : |∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x| ≤ (mulCeilS (degL1Upper t 2) (rPowS t.r 2) : ℝ) / S_REAL := hterm 2
  have h3 : |∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x| ≤ (mulCeilS (degL1Upper t 3) (rPowS t.r 3) : ℝ) / S_REAL := hterm 3
  have h4 : |∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x| ≤ (mulCeilS (degL1Upper t 4) (rPowS t.r 4) : ℝ) / S_REAL := hterm 4
  have h5 : |∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x| ≤ (mulCeilS (degL1Upper t 5) (rPowS t.r 5) : ℝ) / S_REAL := hterm 5
  have h6 : |∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x| ≤ (mulCeilS (degL1Upper t 6) (rPowS t.r 6) : ℝ) / S_REAL := hterm 6
  have h7 : |∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x| ≤ (mulCeilS (degL1Upper t 7) (rPowS t.r 7) : ℝ) / S_REAL := hterm 7
  have htri : |f x - signedSlot t 0 0| ≤
      |f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x| +
      |a 0 0 - signedSlot t 0 0| +
      |∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x| +
      |∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x| +
      |∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x| +
      |∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x| +
      |∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x| +
      |∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x| +
      |∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x| := by
    rw [heq]
    have h9 := abs_list_sum_le
      [f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x,
        a 0 0 - signedSlot t 0 0,
        ∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x,
        ∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x,
        ∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x,
        ∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x,
        ∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x,
        ∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x,
        ∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x]
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc] using h9
  simp only [evalRad, nat_add_eq]; push_cast; simp only [add_div]
  linarith

/-! ### Section 3A: Constant, Variable, Negation, Addition, Subtraction, Integer Scaling -/

private lemma scale_le_mLimit : SCALE ≤ M_LIMIT := by
  rw [SCALE_eq, M_LIMIT_eq]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma mLimit_lt_half : M_LIMIT < 2 ^ W1 := by
  rw [M_LIMIT_eq, W1]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)

private lemma two_mul_mLimit_lt_half : 2 * M_LIMIT < 2 ^ W1 := by
  rw [M_LIMIT_eq, W1, ← pow_succ']
  exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)

private lemma eight_mul_mLimit_sq_lt_half : 8 * (M_LIMIT * M_LIMIT) < 2 ^ W1 := by
  rw [M_LIMIT_eq, W1, ← pow_add]
  have h8 : 8 * 2 ^ (120 + 120) = 2 ^ 243 := by
    have : 8 = 2 ^ 3 := rfl
    rw [this, ← pow_add]
  rw [h8]
  exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)

private lemma single_slot_spec (v s : Nat) (hv : v < 2 ^ W) (hs : s < N_SLOTS) :
    v * 2 ^ (s * W) < 2 ^ (N_SLOTS * W) ∧
    (∀ t, slot (v * 2 ^ (s * W)) t = if t = s then v else 0) ∧
    (∑ t ∈ Finset.range N_SLOTS, slot (v * 2 ^ (s * W)) t) = v := by
  have hlt : v * 2 ^ (s * W) < 2 ^ (N_SLOTS * W) := by
    have h1 : v * 2 ^ (s * W) < 2 ^ W * 2 ^ (s * W) :=
      Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos _)
    have h2 : 2 ^ W * 2 ^ (s * W) = 2 ^ ((s + 1) * W) := by
      rw [← pow_add, add_mul, one_mul, add_comm]
    rw [h2] at h1
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right W hs))
  have hslot : ∀ t, slot (v * 2 ^ (s * W)) t = if t = s then v else 0 := by
    intro t
    rw [slot_eq_div_mod]
    by_cases hts : t = s
    · subst hts
      simp only [↓reduceIte, Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.mod_eq_of_lt hv]
    · simp only [hts, ↓reduceIte]
      rcases Nat.lt_or_gt_of_ne hts with hlt_ts | hgt_ts
      · have hexp : s * W = t * W + (s - t) * W := by
          rw [← add_mul, Nat.add_sub_of_le (Nat.le_of_lt hlt_ts)]
        rw [hexp, pow_add, ← mul_assoc, mul_comm v (2 ^ (t * W)), mul_assoc,
            Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
        have hge : W ≤ (s - t) * W := Nat.le_mul_of_pos_left W (by omega)
        have hdvd : 2 ^ W ∣ 2 ^ ((s - t) * W) := Nat.pow_dvd_pow 2 hge
        exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd _)
      · have hle : (s + 1) * W ≤ t * W := Nat.mul_le_mul_right W hgt_ts
        have hlt2 : v * 2 ^ (s * W) < 2 ^ (t * W) := by
          have h1 : v * 2 ^ (s * W) < 2 ^ W * 2 ^ (s * W) :=
            Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos _)
          have h2 : 2 ^ W * 2 ^ (s * W) = 2 ^ ((s + 1) * W) := by
            rw [← pow_add, add_mul, one_mul, add_comm]
          rw [h2] at h1
          exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hle)
        rw [Nat.div_eq_of_lt hlt2, Nat.zero_mod]
  have hsum : ∑ t ∈ Finset.range N_SLOTS, slot (v * 2 ^ (s * W)) t = v := by
    simp_rw [hslot]
    rw [Finset.sum_ite_eq' (Finset.range N_SLOTS) s (fun _ => v), ite_eq_left_iff]
    intro h; exact absurd (Finset.mem_range.mpr hs) h
  exact ⟨hlt, hslot, hsum⟩

private lemma slot0_lt_of_lt_base {v : Nat} (hv : v < 2 ^ W) : v < 2 ^ (N_SLOTS * W) := by
  have := (single_slot_spec v 0 hv (by decide)).1
  simpa using this

private lemma slot0_spec {v : Nat} (hv : v < 2 ^ W) :
    (∀ t, slot v t = if t = 0 then v else 0) ∧
    (∑ t ∈ Finset.range N_SLOTS, slot v t) = v := by
  have h := single_slot_spec v 0 hv (by decide)
  simpa using h.2

/-- Constant `HTaylor5` enclosing `c` with `|c - (cPos - cNeg)/2^64| ≤ rad0 / 2^64`. -/
def const (cPos cNeg rad0 r : Nat) : HTaylor5 :=
  let m0 := Nat.add cPos cNeg
  { poly := ⟨cPos, cNeg, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    m    := ⟨m0, 0, 0, 0, 0, 0, 0, 0⟩
    rad  := ⟨rad0, 0, 0, 0, 0, 0, 0, 0⟩
    R    := 0
    r    := r
    ok   := Nat.ble m0 M_LIMIT }

lemma const_sound {cPos cNeg rad0 r : Nat} {r_real c : ℝ}
    (hr0 : 0 ≤ r_real) (hr : r_real ≤ (r : ℝ) / S_REAL)
    (hc : |c - ((cPos : ℝ) - (cNeg : ℝ)) / S_REAL| ≤ (rad0 : ℝ) / S_REAL)
    (hok : (const cPos cNeg rad0 r).ok = true) :
    Sound (const cPos cNeg rad0 r) r_real (fun _ => c) := by
  have hm0 : cPos + cNeg ≤ M_LIMIT := by
    simpa [const, nat_add_eq, Nat.ble_eq] using hok
  have hltW : M_LIMIT < 2 ^ W := lt_trans mLimit_lt_half
    (by rw [W1, W]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
  have hcp_lt : cPos < 2 ^ W := lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) hm0) hltW
  have hcn_lt : cNeg < 2 ^ W := lt_of_le_of_lt (le_trans (Nat.le_add_left _ _) hm0) hltW
  have hsp := slot0_spec hcp_lt
  have hsn := slot0_spec hcn_lt
  refine ⟨fun d s => if d.val = 0 ∧ s = 0 then c else 0, ?_⟩
  refine ⟨hok, hr0, hr, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d; fin_cases d
      · exact slot0_lt_of_lt_base hcp_lt
      all_goals exact Nat.two_pow_pos _
    · intro d; fin_cases d
      · exact slot0_lt_of_lt_base hcn_lt
      all_goals exact Nat.two_pow_pos _
    · intro d s hs; fin_cases d
      · simp only [const, HPoly5.pos] at hs
        rw [hsp.1 s] at hs
        split_ifs at hs with h0
        · subst h0; exact ⟨by decide, by decide⟩
        · exact absurd rfl hs
      all_goals simp [const, HPoly5.pos, slot_zero] at hs
    · intro d s hs; fin_cases d
      · simp only [const, HPoly5.neg] at hs
        rw [hsn.1 s] at hs
        split_ifs at hs with h0
        · subst h0; exact ⟨by decide, by decide⟩
        · exact absurd rfl hs
      all_goals simp [const, HPoly5.neg, slot_zero] at hs
    · intro d; fin_cases d
      · simp only [const, HPoly5.pos, HPoly5.neg, Deg8.get, nat_add_eq]
        rw [Finset.sum_add_distrib, hsp.2, hsn.2]
      all_goals simp [const, HPoly5.pos, HPoly5.neg, Deg8.get, slot_zero]
    · intro d; fin_cases d
      · exact hm0
      all_goals exact Nat.zero_le _
  · intro d s hnv
    split_ifs with h
    · exfalso; exact hnv (by rw [h.1, h.2]; exact ⟨by decide, by decide⟩)
    · rfl
  · intro d s hv
    fin_cases d
    · have hs0 : s = 0 := by
        have hr := slot_reconstruct hv.1
        have hsum : e0Of s + e1Of s + e2Of s + e3Of s ≤ 0 := hv.2
        simp only [slotIdx, nat_add_eq, nat_mul_eq] at hr
        omega
      subst hs0
      simp only [and_self, ↓reduceIte, signedSlot, const, HPoly5.pos, HPoly5.neg,
        Deg8.get, hsp.1 0, hsn.1 0]
      exact hc
    all_goals
      simp [signedSlot, const, HPoly5.pos, HPoly5.neg, Deg8.get, slot_zero]
  · intro x _
    have hm0x : monom 0 0 x = 1 := by
      simp [monom, e0Of, e1Of, e2Of, e3Of, e4Of, nat_div_eq, nat_mod_eq]
    have hsum : (∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS,
        (if d.val = 0 ∧ s = 0 then c else 0) * monom d.val s x) = c := by
      rw [Finset.sum_eq_single (0 : Fin 8)]
      · rw [Finset.sum_eq_single 0]
        · simp [hm0x]
        · intro s _ hs; simp [hs]
        · intro h; exact absurd (Finset.mem_range.mpr (by decide)) h
      · intro d _ hd
        refine Finset.sum_eq_zero fun s _ => ?_
        have : d.val ≠ 0 := fun h => hd (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ 0) h
    rw [hsum, sub_self, abs_zero]
    simp [const]

/-- Exact integer constant `k` in `HTaylor5`. -/
def constInt (k : Int) (r : Nat) : HTaylor5 :=
  match k with
  | Int.ofNat n => const (Nat.mul n SCALE) 0 0 r
  | Int.negSucc n => const 0 (Nat.mul (Nat.add n 1) SCALE) 0 r

lemma constInt_sound (k : Int) {r : Nat} {r_real : ℝ}
    (hr0 : 0 ≤ r_real) (hr : r_real ≤ (r : ℝ) / S_REAL)
    (hok : (constInt k r).ok = true) :
    Sound (constInt k r) r_real (fun _ => (k : ℝ)) := by
  cases k with
  | ofNat n =>
    refine const_sound hr0 hr ?_ hok
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast, nat_mul_eq, Nat.cast_mul, cast_SCALE,
      Nat.cast_zero, sub_zero, mul_div_cancel_right₀ _ (ne_of_gt S_REAL_pos), sub_self, abs_zero,
      zero_div, le_refl]
  | negSucc n =>
    refine const_sound hr0 hr ?_ hok
    simp only [Int.cast_negSucc, nat_mul_eq, nat_add_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      cast_SCALE, Nat.cast_zero, zero_sub, neg_div, mul_div_cancel_right₀ _ (ne_of_gt S_REAL_pos),
      sub_neg_eq_add, neg_add_cancel, abs_zero, zero_div, le_refl]

/-- Rigorous enclosure of exact rational `(p : ℝ) / (q : ℝ)` (`q > 0`) with `rad0 = 1`. -/
def constRat (p : Int) (q r : Nat) : HTaylor5 :=
  if Nat.beq q 0 then
    { poly := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
      m := Deg8.zero, rad := Deg8.zero, R := 0, r := r, ok := false }
  else
    let a := Nat.div (Nat.mul p.natAbs SCALE) q
    if p < 0 then const 0 a 1 r else const a 0 1 r

lemma constRat_sound (p : Int) {q r : Nat} {r_real : ℝ}
    (hq : 0 < q) (hr0 : 0 ≤ r_real) (hr : r_real ≤ (r : ℝ) / S_REAL)
    (hok : (constRat p q r).ok = true) :
    Sound (constRat p q r) r_real (fun _ => (p : ℝ) / (q : ℝ)) := by
  have hqb : Nat.beq q 0 = false := by cases q with | zero => omega | succ _ => rfl
  simp only [constRat, hqb, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  set a := Nat.div (Nat.mul p.natAbs SCALE) q
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have ha_err : |(p.natAbs : ℝ) / (q : ℝ) - (a : ℝ) / S_REAL| ≤ (1 : ℝ) / S_REAL := by
    have hdm : (p.natAbs * SCALE : Nat) = q * a + (p.natAbs * SCALE) % q :=
      (Nat.div_add_mod (p.natAbs * SCALE) q).symm
    have hmod_lt : ((p.natAbs * SCALE) % q : Nat) < q := Nat.mod_lt _ hq
    have hdmR : (p.natAbs : ℝ) * S_REAL = (q : ℝ) * (a : ℝ) + (((p.natAbs * SCALE) % q : Nat) : ℝ) := by
      rw [← cast_SCALE]; exact_mod_cast hdm
    have hdiff : (p.natAbs : ℝ) / (q : ℝ) - (a : ℝ) / S_REAL =
        (((p.natAbs * SCALE) % q : Nat) : ℝ) / ((q : ℝ) * S_REAL) := by
      field_simp [ne_of_gt hqR, ne_of_gt S_REAL_pos]
      linarith
    rw [hdiff, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_pos hqR S_REAL_pos).le)]
    rw [div_le_div_iff₀ (mul_pos hqR S_REAL_pos) S_REAL_pos, one_mul]
    have hmr : (((p.natAbs * SCALE) % q : Nat) : ℝ) ≤ (q : ℝ) := by exact_mod_cast le_of_lt hmod_lt
    exact mul_le_mul_of_nonneg_right hmr S_REAL_pos.le
  split_ifs at hok ⊢ with hp
  · refine const_sound hr0 hr ?_ hok
    have hp_cast : (p : ℝ) = -(p.natAbs : ℝ) := by
      have : p = -(p.natAbs : Int) := (Int.eq_neg_natAbs_of_nonpos (le_of_lt hp))
      exact_mod_cast this
    rw [hp_cast, Nat.cast_zero, Nat.cast_one, zero_sub, neg_div, neg_div, sub_neg_eq_add]
    have hrew : -((p.natAbs : ℝ) / (q : ℝ)) + (a : ℝ) / S_REAL = -((p.natAbs : ℝ) / (q : ℝ) - (a : ℝ) / S_REAL) := by ring
    rw [hrew, abs_neg]; exact ha_err
  · refine const_sound hr0 hr ?_ hok
    have hp_nn : 0 ≤ p := Int.not_lt.mp hp
    have hp_cast : (p : ℝ) = (p.natAbs : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hp_nn]
    rw [hp_cast, Nat.cast_zero, Nat.cast_one, sub_zero]
    exact ha_err

/-- Kronecker slot index of the degree-1 monomial `x_i` (`i : Fin 5`). -/
@[inline] def unitSlot : Fin 5 → Nat
  | ⟨0, _⟩ => 512
  | ⟨1, _⟩ => 64
  | ⟨2, _⟩ => 8
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 0

lemma unitSlot_valid (i : Fin 5) : validSlot 1 (unitSlot i) := by
  fin_cases i <;> decide

lemma unitSlot_lt (i : Fin 5) : unitSlot i < N_SLOTS := (unitSlot_valid i).1

lemma unitSlot_inj : Function.Injective unitSlot := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [unitSlot]

lemma monom_unitSlot (i : Fin 5) (x : Fin 5 → ℝ) : monom 1 (unitSlot i) x = x i := by
  fin_cases i <;>
    simp [monom, unitSlot, e0Of, e1Of, e2Of, e3Of, e4Of, nat_div_eq, nat_mod_eq]

lemma validSlot_one_iff {s : Nat} : validSlot 1 s ↔ ∃ i : Fin 5, s = unitSlot i := by
  constructor
  · intro hv
    have hr := slot_reconstruct hv.1
    have hs := hv.2
    simp only [slotIdx, nat_add_eq, nat_mul_eq] at hr
    by_cases h0 : e0Of s = 1
    · refine ⟨0, ?_⟩; simp only [unitSlot]; omega
    · by_cases h1 : e1Of s = 1
      · refine ⟨1, ?_⟩; simp only [unitSlot]; omega
      · by_cases h2 : e2Of s = 1
        · refine ⟨2, ?_⟩; simp only [unitSlot]; omega
        · by_cases h3 : e3Of s = 1
          · refine ⟨3, ?_⟩; simp only [unitSlot]; omega
          · refine ⟨4, ?_⟩; simp only [unitSlot]; omega
  · rintro ⟨i, rfl⟩; exact unitSlot_valid i

/-- Variable `c + x_i` in `HTaylor5` (enclosing `fun x => c + x i`). -/
def var (i : Fin 5) (cPos cNeg rad0 r : Nat) : HTaylor5 :=
  let m0 := Nat.add cPos cNeg
  let p1 := Nat.shiftLeft SCALE (Nat.mul (unitSlot i) W)
  { poly := ⟨cPos, cNeg, p1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    m    := ⟨m0, SCALE, 0, 0, 0, 0, 0, 0⟩
    rad  := ⟨rad0, 0, 0, 0, 0, 0, 0, 0⟩
    R    := 0
    r    := r
    ok   := Nat.ble m0 M_LIMIT }

lemma var_sound (i : Fin 5) {cPos cNeg rad0 r : Nat} {r_real c : ℝ}
    (hr0 : 0 ≤ r_real) (hr : r_real ≤ (r : ℝ) / S_REAL)
    (hc : |c - ((cPos : ℝ) - (cNeg : ℝ)) / S_REAL| ≤ (rad0 : ℝ) / S_REAL)
    (hok : (var i cPos cNeg rad0 r).ok = true) :
    Sound (var i cPos cNeg rad0 r) r_real (fun x => c + x i) := by
  have hm0 : cPos + cNeg ≤ M_LIMIT := by
    simpa [var, nat_add_eq, Nat.ble_eq] using hok
  have hltW : M_LIMIT < 2 ^ W := lt_trans mLimit_lt_half
    (by rw [W1, W]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
  have hcp_lt : cPos < 2 ^ W := lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) hm0) hltW
  have hcn_lt : cNeg < 2 ^ W := lt_of_le_of_lt (le_trans (Nat.le_add_left _ _) hm0) hltW
  have hsc_lt : SCALE < 2 ^ W := lt_of_le_of_lt scale_le_mLimit hltW
  have hsp := slot0_spec hcp_lt
  have hsn := slot0_spec hcn_lt
  have hp1_eq : Nat.shiftLeft SCALE (Nat.mul (unitSlot i) W) = SCALE * 2 ^ (unitSlot i * W) := by
    rw [nat_shl_eq, nat_mul_eq]
  have hp1 := single_slot_spec SCALE (unitSlot i) hsc_lt (unitSlot_lt i)
  refine ⟨fun d s => if d.val = 0 ∧ s = 0 then c else if d.val = 1 ∧ s = unitSlot i then 1 else 0, ?_⟩
  refine ⟨hok, hr0, hr, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d; fin_cases d
      · exact slot0_lt_of_lt_base hcp_lt
      · simp only [var, HPoly5.pos, hp1_eq]; exact hp1.1
      all_goals exact Nat.two_pow_pos _
    · intro d; fin_cases d
      · exact slot0_lt_of_lt_base hcn_lt
      all_goals exact Nat.two_pow_pos _
    · intro d s hs; fin_cases d
      · simp only [var, HPoly5.pos] at hs
        rw [hsp.1 s] at hs
        split_ifs at hs with h0
        · subst h0; exact ⟨by decide, by decide⟩
        · exact absurd rfl hs
      · simp only [var, HPoly5.pos, hp1_eq] at hs
        rw [hp1.2.1 s] at hs
        split_ifs at hs with h1
        · subst h1; exact unitSlot_valid i
        · exact absurd rfl hs
      all_goals simp [var, HPoly5.pos, slot_zero] at hs
    · intro d s hs; fin_cases d
      · simp only [var, HPoly5.neg] at hs
        rw [hsn.1 s] at hs
        split_ifs at hs with h0
        · subst h0; exact ⟨by decide, by decide⟩
        · exact absurd rfl hs
      all_goals simp [var, HPoly5.neg, slot_zero] at hs
    · intro d; fin_cases d
      · simp only [var, HPoly5.pos, HPoly5.neg, Deg8.get, nat_add_eq]
        rw [Finset.sum_add_distrib, hsp.2, hsn.2]
      · simp only [var, HPoly5.pos, HPoly5.neg, Deg8.get, slot_zero, add_zero, hp1_eq]
        exact le_of_eq hp1.2.2
      all_goals simp [var, HPoly5.pos, HPoly5.neg, Deg8.get, slot_zero]
    · intro d; fin_cases d
      · exact hm0
      · exact scale_le_mLimit
      all_goals exact Nat.zero_le _
  · intro d s hnv
    split_ifs with h0 h1
    · exfalso; exact hnv (by rw [h0.1, h0.2]; exact ⟨by decide, by decide⟩)
    · exfalso; exact hnv (by rw [h1.1, h1.2]; exact unitSlot_valid i)
    · rfl
  · intro d s hv
    fin_cases d
    · have hs0 : s = 0 := by
        have hr := slot_reconstruct hv.1
        have hsum : e0Of s + e1Of s + e2Of s + e3Of s ≤ 0 := hv.2
        simp only [slotIdx, nat_add_eq, nat_mul_eq] at hr
        omega
      subst hs0
      simp only [and_self, ↓reduceIte, signedSlot, var, HPoly5.pos, HPoly5.neg,
        Deg8.get, hsp.1 0, hsn.1 0]
      exact hc
    · simp only [signedSlot, var, HPoly5.pos, HPoly5.neg, Deg8.get, hp1_eq, hp1.2.1 s, slot_zero]
      by_cases hsi : s = unitSlot i
      · subst hsi
        simp [cast_SCALE, div_self (ne_of_gt S_REAL_pos)]
      · simp [hsi]
    all_goals
      simp [signedSlot, var, HPoly5.pos, HPoly5.neg, Deg8.get, slot_zero]
  · intro x _
    have hm0x : monom 0 0 x = 1 := by
      simp [monom, e0Of, e1Of, e2Of, e3Of, e4Of, nat_div_eq, nat_mod_eq]
    have h0 : (∑ s ∈ Finset.range N_SLOTS,
        (if (0 : Nat) = 0 ∧ s = 0 then c else if (0 : Nat) = 1 ∧ s = unitSlot i then 1 else 0) *
        monom 0 s x) = c := by
      rw [Finset.sum_eq_single 0]
      · simp [hm0x]
      · intro s _ hs; simp [hs]
      · intro h; exact absurd (Finset.mem_range.mpr (by decide)) h
    have h1 : (∑ s ∈ Finset.range N_SLOTS,
        (if (1 : Nat) = 0 ∧ s = 0 then c else if (1 : Nat) = 1 ∧ s = unitSlot i then 1 else 0) *
        monom 1 s x) = x i := by
      rw [Finset.sum_eq_single (unitSlot i)]
      · simp [monom_unitSlot]
      · intro s _ hs; simp [hs]
      · intro h; exact absurd (Finset.mem_range.mpr (unitSlot_lt i)) h
    have hsum : (∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS,
        (if d.val = 0 ∧ s = 0 then c else if d.val = 1 ∧ s = unitSlot i then 1 else 0) *
        monom d.val s x) = c + x i := by
      rw [sum_fin8_val (fun d k => ∑ s ∈ Finset.range N_SLOTS,
        (if d.val = 0 ∧ s = 0 then c else if d.val = 1 ∧ s = unitSlot i then 1 else 0) *
        monom k s x)]
      have h0' : (∑ s ∈ Finset.range N_SLOTS,
          (if (0 : Fin 8).val = 0 ∧ s = 0 then c else if (0 : Fin 8).val = 1 ∧ s = unitSlot i then 1 else 0) *
          monom 0 s x) = c := h0
      have h1' : (∑ s ∈ Finset.range N_SLOTS,
          (if (1 : Fin 8).val = 0 ∧ s = 0 then c else if (1 : Fin 8).val = 1 ∧ s = unitSlot i then 1 else 0) *
          monom 1 s x) = x i := h1
      rw [h0', h1']
      have hzero : ∀ d : Fin 8, d.val ≠ 0 → d.val ≠ 1 → ∀ k,
          (∑ s ∈ Finset.range N_SLOTS,
            (if d.val = 0 ∧ s = 0 then c else if d.val = 1 ∧ s = unitSlot i then 1 else 0) *
            monom k s x) = 0 := fun d hd0 hd1 k =>
        Finset.sum_eq_zero fun s _ => by simp [hd0, hd1]
      rw [hzero 2 (by decide) (by decide), hzero 3 (by decide) (by decide),
          hzero 4 (by decide) (by decide), hzero 5 (by decide) (by decide),
          hzero 6 (by decide) (by decide), hzero 7 (by decide) (by decide)]
      ring
    rw [hsum, sub_self, abs_zero]
    simp [var]

/-- Coordinate variable `x_i` (`i : Fin 5`) in `HTaylor5`. -/
def coord (i : Fin 5) (r : Nat) : HTaylor5 := var i 0 0 0 r

lemma coord_sound (i : Fin 5) {r : Nat} {r_real : ℝ}
    (hr0 : 0 ≤ r_real) (hr : r_real ≤ (r : ℝ) / S_REAL) :
    Sound (coord i r) r_real (fun x => x i) := by
  have hok : (var i 0 0 0 r).ok = true := by
    simp only [var, nat_add_eq, add_zero, Nat.ble_eq]; exact Nat.zero_le _
  have h := var_sound i (c := 0) hr0 hr (by simp) hok
  simpa [coord] using h

/-- Negation `-t` in `HTaylor5` (exact, swaps `pos` and `neg`). -/
def neg (t : HTaylor5) : HTaylor5 :=
  { poly := ⟨t.poly.n0, t.poly.p0, t.poly.n1, t.poly.p1,
             t.poly.n2, t.poly.p2, t.poly.n3, t.poly.p3,
             t.poly.n4, t.poly.p4, t.poly.n5, t.poly.p5,
             t.poly.n6, t.poly.p6, t.poly.n7, t.poly.p7⟩
    m    := t.m
    rad  := t.rad
    R    := t.R
    r    := t.r
    ok   := t.ok }

private lemma neg_poly_pos (t : HTaylor5) (d : Fin 8) : (neg t).poly.pos d = t.poly.neg d := by
  fin_cases d <;> rfl

private lemma neg_poly_neg (t : HTaylor5) (d : Fin 8) : (neg t).poly.neg d = t.poly.pos d := by
  fin_cases d <;> rfl

lemma neg_sound {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    (ht : Sound t r_real f) : Sound (neg t) r_real (fun x => -f x) := by
  rcases ht with ⟨a, hs⟩
  refine ⟨fun d s => -a d s, ?_⟩
  refine ⟨hs.ok_true, hs.r_nonneg, hs.r_bound, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun d => by rw [neg_poly_pos]; exact hs.valid.neg_lt d,
            fun d => by rw [neg_poly_neg]; exact hs.valid.pos_lt d,
            fun d s h => by rw [neg_poly_pos] at h; exact hs.valid.neg_supp d s h,
            fun d s h => by rw [neg_poly_neg] at h; exact hs.valid.pos_supp d s h,
            fun d => by
              simp_rw [neg_poly_pos, neg_poly_neg, add_comm (slot (t.poly.neg d) _)]
              exact hs.valid.l1_le d,
            hs.valid.m_le⟩
  · intro d s hnv; rw [hs.a_supp d s hnv, neg_zero]
  · intro d s hv
    have hsgn : signedSlot (neg t) d s = -signedSlot t d s := by
      simp only [signedSlot, neg_poly_pos, neg_poly_neg]; ring
    rw [hsgn, show -a d s - -signedSlot t d s = -(a d s - signedSlot t d s) by ring, abs_neg]
    exact hs.coeff_bound d s hv
  · intro x hx
    have hsum : (∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, -a d s * monom d.val s x) =
        -(∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) := by
      simp_rw [neg_mul, Finset.sum_neg_distrib]
    rw [hsum, show -f x - -(∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) =
      -(f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) by ring, abs_neg]
    exact hs.rem_bound x hx

/-- Single-degree exact SWAR addition + branchless cancellation + L1 measurement. -/
@[inline] def addDeg (ap an bp bn : Nat) : (Nat × Nat) × Nat :=
  let sp := Nat.add ap bp
  let sn := Nat.add an bn
  let c := cancelOnly sp sn
  (c, Nat.add (sumSlots LOG_SLOTS c.1) (sumSlots LOG_SLOTS c.2))

private lemma addDeg_spec {d ap an bp bn ma mb : Nat}
    (hap : ap < 2 ^ (N_SLOTS * W)) (han : an < 2 ^ (N_SLOTS * W))
    (hbp : bp < 2 ^ (N_SLOTS * W)) (hbn : bn < 2 ^ (N_SLOTS * W))
    (hap_s : ∀ s, slot ap s ≠ 0 → validSlot d s)
    (han_s : ∀ s, slot an s ≠ 0 → validSlot d s)
    (hbp_s : ∀ s, slot bp s ≠ 0 → validSlot d s)
    (hbn_s : ∀ s, slot bn s ≠ 0 → validSlot d s)
    (hma : (∑ s ∈ Finset.range N_SLOTS, (slot ap s + slot an s)) ≤ ma)
    (hmb : (∑ s ∈ Finset.range N_SLOTS, (slot bp s + slot bn s)) ≤ mb)
    (hmal : ma ≤ M_LIMIT) (hmbl : mb ≤ M_LIMIT) :
    (addDeg ap an bp bn).1.1 < 2 ^ (N_SLOTS * W) ∧
    (addDeg ap an bp bn).1.2 < 2 ^ (N_SLOTS * W) ∧
    (∀ s, slot (addDeg ap an bp bn).1.1 s ≠ 0 → validSlot d s) ∧
    (∀ s, slot (addDeg ap an bp bn).1.2 s ≠ 0 → validSlot d s) ∧
    (∑ s ∈ Finset.range N_SLOTS,
      (slot (addDeg ap an bp bn).1.1 s + slot (addDeg ap an bp bn).1.2 s)) = (addDeg ap an bp bn).2 ∧
    (∀ s, ((slot (addDeg ap an bp bn).1.1 s : ℝ) - (slot (addDeg ap an bp bn).1.2 s : ℝ)) =
      ((slot ap s : ℝ) - (slot an s : ℝ)) + ((slot bp s : ℝ) - (slot bn s : ℝ))) := by
  have hsum_half : ma + mb < 2 ^ W1 := lt_of_le_of_lt (by omega) two_mul_mLimit_lt_half
  have hsum_W : ma + mb < 2 ^ W := lt_trans hsum_half
    (by rw [W1, W]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
  obtain ⟨hsp, hsn, hsp_s, hsn_s, hsl1, hsreal⟩ :=
    addPair_spec hap han hbp hbn hap_s han_s hbp_s hbn_s hma hmb hsum_W
  dsimp only [addPair] at hsp hsn hsp_s hsn_s hsl1 hsreal
  set sp := Nat.add ap bp
  set sn := Nat.add an bn
  have hsp_slot_lt : ∀ s < N_SLOTS, slot sp s < 2 ^ W1 := by
    intro s hs
    have h1 := le_trans (Nat.le_add_right _ _)
      (Finset.single_le_sum (f := fun t => slot sp t + slot sn t)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
    exact lt_of_le_of_lt (le_trans h1 hsl1) hsum_half
  have hsn_slot_lt : ∀ s < N_SLOTS, slot sn s < 2 ^ W1 := by
    intro s hs
    have h1 := le_trans (Nat.le_add_left _ _)
      (Finset.single_le_sum (f := fun t => slot sp t + slot sn t)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
    exact lt_of_le_of_lt (le_trans h1 hsl1) hsum_half
  obtain ⟨hcp, hcn, hcp_slot, hcn_slot⟩ := cancelOnly_spec hsp hsn hsp_slot_lt hsn_slot_lt
  set cp := (cancelOnly sp sn).1
  set cn := (cancelOnly sp sn).2
  have hcp_sum_lt : (∑ s ∈ Finset.range N_SLOTS, slot cp s) < 2 ^ W := by
    have hle : (∑ s ∈ Finset.range N_SLOTS, slot cp s) ≤
        ∑ s ∈ Finset.range N_SLOTS, (slot sp s + slot sn s) :=
      Finset.sum_le_sum fun s _ => by rw [hcp_slot s]; exact le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _)
    exact lt_of_le_of_lt (le_trans hle hsl1) hsum_W
  have hcn_sum_lt : (∑ s ∈ Finset.range N_SLOTS, slot cn s) < 2 ^ W := by
    have hle : (∑ s ∈ Finset.range N_SLOTS, slot cn s) ≤
        ∑ s ∈ Finset.range N_SLOTS, (slot sp s + slot sn s) :=
      Finset.sum_le_sum fun s _ => by rw [hcn_slot s]; exact le_trans (Nat.sub_le _ _) (Nat.le_add_left _ _)
    exact lt_of_le_of_lt (le_trans hle hsl1) hsum_W
  have hsum_cp : sumSlots LOG_SLOTS cp = ∑ s ∈ Finset.range N_SLOTS, slot cp s := by
    rw [LOG_SLOTS]
    have h := sumSlots_spec 12 cp
      (by rw [two_pow_12_eq_N_SLOTS]; exact hcp)
      (by rw [two_pow_12_eq_N_SLOTS]; exact hcp_sum_lt)
    rwa [two_pow_12_eq_N_SLOTS] at h
  have hsum_cn : sumSlots LOG_SLOTS cn = ∑ s ∈ Finset.range N_SLOTS, slot cn s := by
    rw [LOG_SLOTS]
    have h := sumSlots_spec 12 cn
      (by rw [two_pow_12_eq_N_SLOTS]; exact hcn)
      (by rw [two_pow_12_eq_N_SLOTS]; exact hcn_sum_lt)
    rwa [two_pow_12_eq_N_SLOTS] at h
  change cp < _ ∧ cn < _ ∧ (∀ s, slot cp s ≠ 0 → _) ∧ (∀ s, slot cn s ≠ 0 → _) ∧
    (∑ s ∈ Finset.range N_SLOTS, (slot cp s + slot cn s)) = Nat.add (sumSlots LOG_SLOTS cp) (sumSlots LOG_SLOTS cn) ∧
    (∀ s, ((slot cp s : ℝ) - (slot cn s : ℝ)) = _)
  refine ⟨hcp, hcn, ?_, ?_, ?_, ?_⟩
  · intro s hs; rw [hcp_slot s] at hs
    exact hsp_s s (fun h0 => hs (by rw [h0, Nat.zero_sub]))
  · intro s hs; rw [hcn_slot s] at hs
    exact hsn_s s (fun h0 => hs (by rw [h0, Nat.zero_sub]))
  · rw [Finset.sum_add_distrib, nat_add_eq, hsum_cp, hsum_cn]
  · intro s
    rw [hcp_slot s, hcn_slot s, ← hsreal s]
    by_cases hle : slot sn s ≤ slot sp s
    · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero, sub_zero, Nat.cast_sub hle]
    · have hle' : slot sp s ≤ slot sn s := Nat.le_of_not_le hle
      rw [Nat.sub_eq_zero_of_le hle', Nat.cast_zero, zero_sub, Nat.cast_sub hle']; ring

/-- Exact SWAR addition `t + u` in `HTaylor5` (zero rounding error). -/
def add (t u : HTaylor5) : HTaylor5 :=
  let r0 := addDeg t.poly.p0 t.poly.n0 u.poly.p0 u.poly.n0
  let r1 := addDeg t.poly.p1 t.poly.n1 u.poly.p1 u.poly.n1
  let r2 := addDeg t.poly.p2 t.poly.n2 u.poly.p2 u.poly.n2
  let r3 := addDeg t.poly.p3 t.poly.n3 u.poly.p3 u.poly.n3
  let r4 := addDeg t.poly.p4 t.poly.n4 u.poly.p4 u.poly.n4
  let r5 := addDeg t.poly.p5 t.poly.n5 u.poly.p5 u.poly.n5
  let r6 := addDeg t.poly.p6 t.poly.n6 u.poly.p6 u.poly.n6
  let r7 := addDeg t.poly.p7 t.poly.n7 u.poly.p7 u.poly.n7
  let mNew : Deg8 := ⟨r0.2, r1.2, r2.2, r3.2, r4.2, r5.2, r6.2, r7.2⟩
  { poly := ⟨r0.1.1, r0.1.2, r1.1.1, r1.1.2, r2.1.1, r2.1.2, r3.1.1, r3.1.2,
             r4.1.1, r4.1.2, r5.1.1, r5.1.2, r6.1.1, r6.1.2, r7.1.1, r7.1.2⟩
    m    := mNew
    rad  := t.rad.add u.rad
    R    := Nat.add t.R u.R
    r    := t.r
    ok   := t.ok && u.ok && Nat.beq t.r u.r && mNew.allLe M_LIMIT }

private lemma add_ok_left {t u : HTaylor5} (h : (add t u).ok = true) : t.ok = true := by
  unfold add at h; simp only [Bool.and_eq_true] at h; exact h.1.1.1

private lemma add_ok_right {t u : HTaylor5} (h : (add t u).ok = true) : u.ok = true := by
  unfold add at h; simp only [Bool.and_eq_true] at h; exact h.1.1.2

private lemma add_deg_eq (t u : HTaylor5) (d : Fin 8) :
    (add t u).poly.pos d = (addDeg (t.poly.pos d) (t.poly.neg d) (u.poly.pos d) (u.poly.neg d)).1.1 ∧
    (add t u).poly.neg d = (addDeg (t.poly.pos d) (t.poly.neg d) (u.poly.pos d) (u.poly.neg d)).1.2 ∧
    (add t u).m.get d = (addDeg (t.poly.pos d) (t.poly.neg d) (u.poly.pos d) (u.poly.neg d)).2 := by
  fin_cases d <;> exact ⟨rfl, rfl, rfl⟩

lemma add_sound {t u : HTaylor5} {r_real : ℝ} {f g : (Fin 5 → ℝ) → ℝ}
    (ht : Sound t r_real f) (hu : Sound u r_real g)
    (hok : (add t u).ok = true) :
    Sound (add t u) r_real (fun x => f x + g x) := by
  rcases ht with ⟨a, hsa⟩
  rcases hu with ⟨b, hsb⟩
  have hok_parts : t.ok = true ∧ u.ok = true ∧ t.r = u.r ∧ (add t u).m.allLe M_LIMIT = true := by
    have h := hok
    simp only [add, Bool.and_eq_true, Nat.beq_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have hdeg : ∀ d : Fin 8,
      (add t u).poly.pos d < 2 ^ (N_SLOTS * W) ∧
      (add t u).poly.neg d < 2 ^ (N_SLOTS * W) ∧
      (∀ s, slot ((add t u).poly.pos d) s ≠ 0 → validSlot d.val s) ∧
      (∀ s, slot ((add t u).poly.neg d) s ≠ 0 → validSlot d.val s) ∧
      (∑ s ∈ Finset.range N_SLOTS,
        (slot ((add t u).poly.pos d) s + slot ((add t u).poly.neg d) s)) = (add t u).m.get d ∧
      (∀ s, signedSlot (add t u) d s = signedSlot t d s + signedSlot u d s) := by
    intro d
    obtain ⟨hp, hn, hm⟩ := add_deg_eq t u d
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := addDeg_spec
      (hsa.valid.pos_lt d) (hsa.valid.neg_lt d) (hsb.valid.pos_lt d) (hsb.valid.neg_lt d)
      (hsa.valid.pos_supp d) (hsa.valid.neg_supp d) (hsb.valid.pos_supp d) (hsb.valid.neg_supp d)
      (hsa.valid.l1_le d) (hsb.valid.l1_le d) (hsa.valid.m_le d) (hsb.valid.m_le d)
    refine ⟨hp ▸ h1, hn ▸ h2, hp ▸ h3, hn ▸ h4, ?_, ?_⟩
    · rw [hp, hn, hm]; exact h5
    · intro s; simp only [signedSlot, hp, hn, h6 s]; ring
  refine ⟨fun d s => a d s + b d s, ?_⟩
  refine ⟨hok, hsa.r_nonneg, hsa.r_bound, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun d => (hdeg d).1, fun d => (hdeg d).2.1,
            fun d => (hdeg d).2.2.1, fun d => (hdeg d).2.2.2.1,
            fun d => le_of_eq (hdeg d).2.2.2.2.1,
            Deg8.allLe_iff.mp hok_parts.2.2.2⟩
  · intro d s hnv; rw [hsa.a_supp d s hnv, hsb.a_supp d s hnv, add_zero]
  · intro d s hv
    rw [(hdeg d).2.2.2.2.2 s]
    have hre : a d s + b d s - (signedSlot t d s + signedSlot u d s) =
        (a d s - signedSlot t d s) + (b d s - signedSlot u d s) := by ring
    rw [hre]
    have ha := hsa.coeff_bound d s hv
    have hb := hsb.coeff_bound d s hv
    have hrad : ((add t u).rad.get d : ℝ) / S_REAL =
        (t.rad.get d : ℝ) / S_REAL + (u.rad.get d : ℝ) / S_REAL := by
      simp only [add, Deg8.get_add, Nat.cast_add, add_div]
    rw [hrad]
    exact le_trans (abs_add_le _ _) (add_le_add ha hb)
  · intro x hx
    have hsum : (∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, (a d s + b d s) * monom d.val s x) =
        (∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
        (∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, b d s * monom d.val s x) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hsum]
    have hre : f x + g x -
        ((∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
         (∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, b d s * monom d.val s x)) =
        (f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
        (g x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, b d s * monom d.val s x) := by ring
    rw [hre]
    have hR : ((add t u).R : ℝ) / S_REAL * (normInf x) ^ 8 =
        (t.R : ℝ) / S_REAL * (normInf x) ^ 8 + (u.R : ℝ) / S_REAL * (normInf x) ^ 8 := by
      simp only [add, nat_add_eq, Nat.cast_add, add_div, add_mul]
    rw [hR]
    exact le_trans (abs_add_le _ _) (add_le_add (hsa.rem_bound x hx) (hsb.rem_bound x hx))

/-- Exact SWAR subtraction `t - u` in `HTaylor5`. -/
@[inline] def sub (t u : HTaylor5) : HTaylor5 := add t (neg u)

lemma sub_sound {t u : HTaylor5} {r_real : ℝ} {f g : (Fin 5 → ℝ) → ℝ}
    (ht : Sound t r_real f) (hu : Sound u r_real g)
    (hok : (sub t u).ok = true) :
    Sound (sub t u) r_real (fun x => f x - g x) := by
  simpa [sub, sub_eq_add_neg] using add_sound ht (neg_sound hu) hok

/-- Helper: exact scaling of a packed `Nat` by `k` when `k * L1 < 2^W`. -/
private lemma scaleNat_packed_spec {k x L : Nat}
    (hx_lt : x < 2 ^ (N_SLOTS * W))
    (hl1 : (∑ s ∈ Finset.range N_SLOTS, slot x s) ≤ L)
    (hkL : k * L < 2 ^ W) :
    k * x < 2 ^ (N_SLOTS * W) ∧
    (∀ s, slot (k * x) s = k * slot x s) := by
  have hslot_lt : ∀ s < N_SLOTS, k * slot x s < 2 ^ W := by
    intro s hs
    have h1 := Finset.single_le_sum (f := slot x) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left k (le_trans h1 hl1)) hkL
  have heq : k * x = ∑ s ∈ Finset.range N_SLOTS, (k * slot x s) * (2 ^ W) ^ s := by
    conv_lhs => rw [← sum_slot_eq N_SLOTS x hx_lt]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by ring
  obtain ⟨hlt, hslot⟩ := slot_sum_base_lt N_SLOTS (fun s => k * slot x s) hslot_lt
  rw [heq]
  refine ⟨hlt, fun s => ?_⟩
  rw [hslot s]
  split_ifs with hs
  · rfl
  · have hx0 : slot x s = 0 := slot_eq_zero_of_lt
      (lt_of_lt_of_le hx_lt (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right W (Nat.le_of_not_lt hs))))
    rw [hx0, mul_zero]

/-- Exact integer scalar multiplication `k * t` in `HTaylor5` (zero rounding error). -/
def scaleNat (k : Nat) (t : HTaylor5) : HTaylor5 :=
  let mNew := t.m.scaleNat k
  if Nat.beq k 0 then const 0 0 0 t.r
  else
    let okNew := t.ok && mNew.allLe M_LIMIT
    if okNew then
      { poly := ⟨Nat.mul k t.poly.p0, Nat.mul k t.poly.n0,
                 Nat.mul k t.poly.p1, Nat.mul k t.poly.n1,
                 Nat.mul k t.poly.p2, Nat.mul k t.poly.n2,
                 Nat.mul k t.poly.p3, Nat.mul k t.poly.n3,
                 Nat.mul k t.poly.p4, Nat.mul k t.poly.n4,
                 Nat.mul k t.poly.p5, Nat.mul k t.poly.n5,
                 Nat.mul k t.poly.p6, Nat.mul k t.poly.n6,
                 Nat.mul k t.poly.p7, Nat.mul k t.poly.n7⟩
        m    := mNew
        rad  := t.rad.scaleNat k
        R    := Nat.mul k t.R
        r    := t.r
        ok   := true }
    else
      { t with ok := false }

lemma scaleNat_sound (k : Nat) {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    (ht : Sound t r_real f) (hok : (scaleNat k t).ok = true) :
    Sound (scaleNat k t) r_real (fun x => (k : ℝ) * f x) := by
  rcases ht with ⟨a, hs⟩
  by_cases hk0 : k = 0
  · subst hk0
    have h0 : scaleNat 0 t = const 0 0 0 t.r := by simp [scaleNat]
    rw [h0] at hok ⊢
    simpa using const_sound (c := 0) hs.r_nonneg hs.r_bound (by simp) hok
  · have hkb : Nat.beq k 0 = false := by cases k with | zero => contradiction | succ _ => rfl
    simp only [scaleNat, hkb, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    split_ifs at hok with hcond
    · simp only [hcond, ↓reduceIte]
      simp only [Bool.and_eq_true] at hcond
      have hm_le : ∀ d : Fin 8, k * t.m.get d ≤ M_LIMIT := by
        intro d
        have := Deg8.allLe_iff.mp hcond.2 d
        simpa [Deg8.get_scaleNat] using this
      have hltW : M_LIMIT < 2 ^ W := lt_trans mLimit_lt_half
        (by rw [W1, W]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
      set out : HTaylor5 :=
        { poly := ⟨Nat.mul k t.poly.p0, Nat.mul k t.poly.n0,
                   Nat.mul k t.poly.p1, Nat.mul k t.poly.n1,
                   Nat.mul k t.poly.p2, Nat.mul k t.poly.n2,
                   Nat.mul k t.poly.p3, Nat.mul k t.poly.n3,
                   Nat.mul k t.poly.p4, Nat.mul k t.poly.n4,
                   Nat.mul k t.poly.p5, Nat.mul k t.poly.n5,
                   Nat.mul k t.poly.p6, Nat.mul k t.poly.n6,
                   Nat.mul k t.poly.p7, Nat.mul k t.poly.n7⟩
          m    := t.m.scaleNat k
          rad  := t.rad.scaleNat k
          R    := Nat.mul k t.R
          r    := t.r
          ok   := true }
      have hpos_eq : ∀ d : Fin 8, out.poly.pos d = k * t.poly.pos d := fun d => by fin_cases d <;> rfl
      have hneg_eq : ∀ d : Fin 8, out.poly.neg d = k * t.poly.neg d := fun d => by fin_cases d <;> rfl
      have hsp : ∀ d : Fin 8, k * t.poly.pos d < 2 ^ (N_SLOTS * W) ∧
          ∀ s, slot (k * t.poly.pos d) s = k * slot (t.poly.pos d) s := fun d =>
        scaleNat_packed_spec (hs.valid.pos_lt d)
          (le_trans (Finset.sum_le_sum fun _ _ => Nat.le_add_right _ _) (hs.valid.l1_le d))
          (lt_of_le_of_lt (hm_le d) hltW)
      have hsn : ∀ d : Fin 8, k * t.poly.neg d < 2 ^ (N_SLOTS * W) ∧
          ∀ s, slot (k * t.poly.neg d) s = k * slot (t.poly.neg d) s := fun d =>
        scaleNat_packed_spec (hs.valid.neg_lt d)
          (le_trans (Finset.sum_le_sum fun _ _ => Nat.le_add_left _ _) (hs.valid.l1_le d))
          (lt_of_le_of_lt (hm_le d) hltW)
      refine ⟨fun d s => (k : ℝ) * a d s, ?_⟩
      refine ⟨rfl, hs.r_nonneg, hs.r_bound, ?_, ?_, ?_, ?_⟩
      · refine ⟨fun d => by rw [hpos_eq d]; exact (hsp d).1,
                fun d => by rw [hneg_eq d]; exact (hsn d).1,
                fun d s h => by
                  rw [hpos_eq d, (hsp d).2 s] at h
                  exact hs.valid.pos_supp d s (right_ne_zero_of_mul h),
                fun d s h => by
                  rw [hneg_eq d, (hsn d).2 s] at h
                  exact hs.valid.neg_supp d s (right_ne_zero_of_mul h),
                fun d => by
                  change (∑ s ∈ Finset.range N_SLOTS,
                    (slot (out.poly.pos d) s + slot (out.poly.neg d) s)) ≤ (t.m.scaleNat k).get d
                  simp_rw [hpos_eq d, hneg_eq d, (hsp d).2, (hsn d).2, ← Nat.mul_add, ← Finset.mul_sum,
                    Deg8.get_scaleNat]
                  exact Nat.mul_le_mul_left k (hs.valid.l1_le d),
                fun d => by
                  change (t.m.scaleNat k).get d ≤ M_LIMIT
                  rw [Deg8.get_scaleNat]; exact hm_le d⟩
      · intro d s hnv; rw [hs.a_supp d s hnv, mul_zero]
      · intro d s hv
        have hsgn : signedSlot out d s = (k : ℝ) * signedSlot t d s := by
          simp only [signedSlot, hpos_eq d, hneg_eq d, (hsp d).2 s, (hsn d).2 s, Nat.cast_mul]; ring
        rw [hsgn, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
        have hrad : (out.rad.get d : ℝ) / S_REAL = (k : ℝ) * ((t.rad.get d : ℝ) / S_REAL) := by
          simp only [out, Deg8.get_scaleNat, Nat.cast_mul]; ring
        rw [hrad]
        exact mul_le_mul_of_nonneg_left (hs.coeff_bound d s hv) (Nat.cast_nonneg k)
      · intro x hx
        have hsum : (∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, (k : ℝ) * a d s * monom d.val s x) =
            (k : ℝ) * ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [hsum, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
        have hR : ((Nat.mul k t.R : Nat) : ℝ) / S_REAL * (normInf x) ^ 8 =
            (k : ℝ) * ((t.R : ℝ) / S_REAL * (normInf x) ^ 8) := by
          rw [nat_mul_eq, Nat.cast_mul]; ring
        rw [hR]
        exact mul_le_mul_of_nonneg_left (hs.rem_bound x hx) (Nat.cast_nonneg k)

/-- Exact integer scalar multiplication `k * t` for any `k : Int` (zero rounding error). -/
def scaleInt (k : Int) (t : HTaylor5) : HTaylor5 :=
  if k < 0 then scaleNat k.natAbs (neg t) else scaleNat k.natAbs t

lemma scaleInt_sound (k : Int) {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    (ht : Sound t r_real f) (hok : (scaleInt k t).ok = true) :
    Sound (scaleInt k t) r_real (fun x => (k : ℝ) * f x) := by
  unfold scaleInt at hok ⊢
  split_ifs at hok ⊢ with hk
  · have h := scaleNat_sound k.natAbs (neg_sound ht) hok
    have hk_cast : (k : ℝ) = -(k.natAbs : ℝ) := by
      have : k = -(k.natAbs : Int) := Int.eq_neg_natAbs_of_nonpos (le_of_lt hk)
      exact_mod_cast this
    have hfun : (fun x => (k.natAbs : ℝ) * -f x) = (fun x => (k : ℝ) * f x) := by
      ext x; rw [hk_cast]; ring
    rwa [hfun] at h
  · have h := scaleNat_sound k.natAbs ht hok
    have hk_cast : (k : ℝ) = (k.natAbs : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Int.not_lt.mp hk)]
    have hfun : (fun x => (k.natAbs : ℝ) * f x) = (fun x => (k : ℝ) * f x) := by
      ext x; rw [hk_cast]
    rwa [hfun] at h

/-! ### Section 3B: Multiplication, Squaring, Cubing, Rational Inversion & Vanishing Lemmas -/

/-- Ceiling shift right by `B_SHIFT = 64`: `⌈n / 2^64⌉`. -/
@[inline] def shiftCeilS (n : Nat) : Nat :=
  Nat.shiftRight (Nat.add n (Nat.sub SCALE 1)) B_SHIFT

lemma shiftCeilS_spec (n : Nat) :
    (n : ℝ) / (S_REAL * S_REAL) ≤ (shiftCeilS n : ℝ) / S_REAL := by
  have hS : (0 : ℝ) < S_REAL := S_REAL_pos
  have hnat : n ≤ shiftCeilS n * SCALE := by
    simp only [shiftCeilS, nat_shr_eq, nat_add_eq, nat_sub_eq, SCALE_eq, B_SHIFT]
    set q := 2 ^ 64
    have hpos : 0 < q := Nat.two_pow_pos 64
    have hdm := Nat.div_add_mod (n + (q - 1)) q
    have hml := Nat.mod_lt (n + (q - 1)) hpos
    have hmul : q * ((n + (q - 1)) / q) = ((n + (q - 1)) / q) * q := mul_comm _ _
    omega
  have hreal : (n : ℝ) ≤ (shiftCeilS n : ℝ) * S_REAL := by
    rw [← cast_SCALE]; exact_mod_cast hnat
  rw [div_le_div_iff₀ (mul_pos hS hS) hS]
  calc (n : ℝ) * S_REAL ≤ ((shiftCeilS n : ℝ) * S_REAL) * S_REAL :=
        mul_le_mul_of_nonneg_right hreal hS.le
    _ = (shiftCeilS n : ℝ) * (S_REAL * S_REAL) := by ring

/-- Normalize a raw accumulated `(pos, neg)` degree pair by branchless cancellation,
    right-shift by `64`, and SWAR L1 measurement. -/
@[inline] def normShiftDeg (pn : Nat × Nat) : (Nat × Nat) × Nat :=
  let c := cancelAndShift pn.1 pn.2
  (c, Nat.add (sumSlots LOG_SLOTS c.1) (sumSlots LOG_SLOTS c.2))

private lemma normShiftDeg_spec {d p n L : Nat}
    (hp : p < 2 ^ (N_SLOTS * W)) (hn : n < 2 ^ (N_SLOTS * W))
    (hp_s : ∀ s, slot p s ≠ 0 → validSlot d s)
    (hn_s : ∀ s, slot n s ≠ 0 → validSlot d s)
    (hl1 : (∑ s ∈ Finset.range N_SLOTS, (slot p s + slot n s)) ≤ L)
    (hL : L < 2 ^ W1) :
    (normShiftDeg (p, n)).1.1 < 2 ^ (N_SLOTS * W) ∧
    (normShiftDeg (p, n)).1.2 < 2 ^ (N_SLOTS * W) ∧
    (∀ s, slot (normShiftDeg (p, n)).1.1 s ≠ 0 → validSlot d s) ∧
    (∀ s, slot (normShiftDeg (p, n)).1.2 s ≠ 0 → validSlot d s) ∧
    (∑ s ∈ Finset.range N_SLOTS,
      (slot (normShiftDeg (p, n)).1.1 s + slot (normShiftDeg (p, n)).1.2 s)) =
      (normShiftDeg (p, n)).2 ∧
    (∀ s, |((slot p s : ℝ) - (slot n s : ℝ)) / (S_REAL * S_REAL) -
      ((slot (normShiftDeg (p, n)).1.1 s : ℝ) - (slot (normShiftDeg (p, n)).1.2 s : ℝ)) / S_REAL|
      ≤ 1 / S_REAL) := by
  have hLW : L < 2 ^ W := lt_trans hL
    (by rw [W1, W]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
  have hp_lt : ∀ s < N_SLOTS, slot p s < 2 ^ W1 := by
    intro s hs
    have h1 := le_trans (Nat.le_add_right _ _)
      (Finset.single_le_sum (f := fun t => slot p t + slot n t)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
    exact lt_of_le_of_lt (le_trans h1 hl1) hL
  have hn_lt : ∀ s < N_SLOTS, slot n s < 2 ^ W1 := by
    intro s hs
    have h1 := le_trans (Nat.le_add_left _ _)
      (Finset.single_le_sum (f := fun t => slot p t + slot n t)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
    exact lt_of_le_of_lt (le_trans h1 hl1) hL
  obtain ⟨hcp, hcn, hcp_s, hcn_s⟩ := cancelAndShift_spec hp hn hp_lt hn_lt
  set cp := (cancelAndShift p n).1
  set cn := (cancelAndShift p n).2
  have hcp_sum_lt : (∑ s ∈ Finset.range N_SLOTS, slot cp s) < 2 ^ W := by
    have hle : (∑ s ∈ Finset.range N_SLOTS, slot cp s) ≤
        ∑ s ∈ Finset.range N_SLOTS, (slot p s + slot n s) :=
      Finset.sum_le_sum fun s _ => by
        rw [hcp_s s]
        exact le_trans (Nat.div_le_self _ _) (le_trans (Nat.sub_le _ _) (Nat.le_add_right _ _))
    exact lt_of_le_of_lt (le_trans hle hl1) hLW
  have hcn_sum_lt : (∑ s ∈ Finset.range N_SLOTS, slot cn s) < 2 ^ W := by
    have hle : (∑ s ∈ Finset.range N_SLOTS, slot cn s) ≤
        ∑ s ∈ Finset.range N_SLOTS, (slot p s + slot n s) :=
      Finset.sum_le_sum fun s _ => by
        rw [hcn_s s]
        exact le_trans (Nat.div_le_self _ _) (le_trans (Nat.sub_le _ _) (Nat.le_add_left _ _))
    exact lt_of_le_of_lt (le_trans hle hl1) hLW
  have hsum_cp : sumSlots LOG_SLOTS cp = ∑ s ∈ Finset.range N_SLOTS, slot cp s := by
    rw [LOG_SLOTS]
    have h := sumSlots_spec 12 cp
      (by rw [two_pow_12_eq_N_SLOTS]; exact hcp)
      (by rw [two_pow_12_eq_N_SLOTS]; exact hcp_sum_lt)
    rwa [two_pow_12_eq_N_SLOTS] at h
  have hsum_cn : sumSlots LOG_SLOTS cn = ∑ s ∈ Finset.range N_SLOTS, slot cn s := by
    rw [LOG_SLOTS]
    have h := sumSlots_spec 12 cn
      (by rw [two_pow_12_eq_N_SLOTS]; exact hcn)
      (by rw [two_pow_12_eq_N_SLOTS]; exact hcn_sum_lt)
    rwa [two_pow_12_eq_N_SLOTS] at h
  change cp < _ ∧ cn < _ ∧ (∀ s, slot cp s ≠ 0 → _) ∧ (∀ s, slot cn s ≠ 0 → _) ∧
    (∑ s ∈ Finset.range N_SLOTS, (slot cp s + slot cn s)) = Nat.add (sumSlots LOG_SLOTS cp) (sumSlots LOG_SLOTS cn) ∧
    (∀ s, |((slot p s : ℝ) - (slot n s : ℝ)) / (S_REAL * S_REAL) -
      ((slot cp s : ℝ) - (slot cn s : ℝ)) / S_REAL| ≤ 1 / S_REAL)
  refine ⟨hcp, hcn, ?_, ?_, ?_, fun s => cancelAndShift_real_err hp hn hp_lt hn_lt s⟩
  · intro s hs; rw [hcp_s s] at hs
    exact hp_s s (fun h0 => hs (by rw [h0, Nat.zero_sub, Nat.zero_div]))
  · intro s hs; rw [hcn_s s] at hs
    exact hn_s s (fun h0 => hs (by rw [h0, Nat.zero_sub, Nat.zero_div]))
  · rw [Finset.sum_add_distrib, nat_add_eq, hsum_cp, hsum_cn]

/-- Explicit list of degree pairs `(d1, d2)` summing to `d : Fin 8`. -/
private def degPairs : Fin 8 → List (Fin 8 × Fin 8)
  | ⟨0, _⟩ => [(0, 0)]
  | ⟨1, _⟩ => [(0, 1), (1, 0)]
  | ⟨2, _⟩ => [(0, 2), (1, 1), (2, 0)]
  | ⟨3, _⟩ => [(0, 3), (1, 2), (2, 1), (3, 0)]
  | ⟨4, _⟩ => [(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)]
  | ⟨5, _⟩ => [(0, 5), (1, 4), (2, 3), (3, 2), (4, 1), (5, 0)]
  | ⟨6, _⟩ => [(0, 6), (1, 5), (2, 4), (3, 3), (4, 2), (5, 1), (6, 0)]
  | ⟨7, _⟩ => [(0, 7), (1, 6), (2, 5), (3, 4), (4, 3), (5, 2), (6, 1), (7, 0)]

/-- Exact unboxed degree-`0..7` raw SWAR convolutions (36 GMP `mulPair`s total). -/
@[inline] def mulDeg0 (th uh : HPoly5) : Nat × Nat :=
  mulPair th.p0 th.n0 uh.p0 uh.n0

@[inline] def mulDeg1 (th uh : HPoly5) : Nat × Nat :=
  addPair (mulPair th.p0 th.n0 uh.p1 uh.n1) (mulPair th.p1 th.n1 uh.p0 uh.n0)

@[inline] def mulDeg2 (th uh : HPoly5) : Nat × Nat :=
  addPair (addPair (mulPair th.p0 th.n0 uh.p2 uh.n2) (mulPair th.p1 th.n1 uh.p1 uh.n1))
          (mulPair th.p2 th.n2 uh.p0 uh.n0)

@[inline] def mulDeg3 (th uh : HPoly5) : Nat × Nat :=
  addPair (addPair (addPair (mulPair th.p0 th.n0 uh.p3 uh.n3) (mulPair th.p1 th.n1 uh.p2 uh.n2))
                   (mulPair th.p2 th.n2 uh.p1 uh.n1))
          (mulPair th.p3 th.n3 uh.p0 uh.n0)

@[inline] def mulDeg4 (th uh : HPoly5) : Nat × Nat :=
  addPair (addPair (addPair (addPair (mulPair th.p0 th.n0 uh.p4 uh.n4) (mulPair th.p1 th.n1 uh.p3 uh.n3))
                            (mulPair th.p2 th.n2 uh.p2 uh.n2))
                   (mulPair th.p3 th.n3 uh.p1 uh.n1))
          (mulPair th.p4 th.n4 uh.p0 uh.n0)

@[inline] def mulDeg5 (th uh : HPoly5) : Nat × Nat :=
  addPair (addPair (addPair (addPair (addPair (mulPair th.p0 th.n0 uh.p5 uh.n5) (mulPair th.p1 th.n1 uh.p4 uh.n4))
                                     (mulPair th.p2 th.n2 uh.p3 uh.n3))
                            (mulPair th.p3 th.n3 uh.p2 uh.n2))
                   (mulPair th.p4 th.n4 uh.p1 uh.n1))
          (mulPair th.p5 th.n5 uh.p0 uh.n0)

@[inline] def mulDeg6 (th uh : HPoly5) : Nat × Nat :=
  addPair (addPair (addPair (addPair (addPair (addPair (mulPair th.p0 th.n0 uh.p6 uh.n6) (mulPair th.p1 th.n1 uh.p5 uh.n5))
                                              (mulPair th.p2 th.n2 uh.p4 uh.n4))
                                     (mulPair th.p3 th.n3 uh.p3 uh.n3))
                            (mulPair th.p4 th.n4 uh.p2 uh.n2))
                   (mulPair th.p5 th.n5 uh.p1 uh.n1))
          (mulPair th.p6 th.n6 uh.p0 uh.n0)

@[inline] def mulDeg7 (th uh : HPoly5) : Nat × Nat :=
  addPair (addPair (addPair (addPair (addPair (addPair (addPair (mulPair th.p0 th.n0 uh.p7 uh.n7) (mulPair th.p1 th.n1 uh.p6 uh.n6))
                                                       (mulPair th.p2 th.n2 uh.p5 uh.n5))
                                              (mulPair th.p3 th.n3 uh.p4 uh.n4))
                                     (mulPair th.p4 th.n4 uh.p3 uh.n3))
                            (mulPair th.p5 th.n5 uh.p2 uh.n2))
                   (mulPair th.p6 th.n6 uh.p1 uh.n1))
          (mulPair th.p7 th.n7 uh.p0 uh.n0)

private def mulDegRaw (th uh : HPoly5) : Fin 8 → Nat × Nat
  | ⟨0, _⟩ => mulDeg0 th uh
  | ⟨1, _⟩ => mulDeg1 th uh
  | ⟨2, _⟩ => mulDeg2 th uh
  | ⟨3, _⟩ => mulDeg3 th uh
  | ⟨4, _⟩ => mulDeg4 th uh
  | ⟨5, _⟩ => mulDeg5 th uh
  | ⟨6, _⟩ => mulDeg6 th uh
  | ⟨7, _⟩ => mulDeg7 th uh

/-- Per-pair coefficient radius contribution in scale `2^64`. -/
@[inline] def mulPairRad (t u : HTaylor5) (d1 d2 : Fin 8) : Nat :=
  Nat.add (mulCeilS (t.rad.get d1) (degL1Upper u d2))
          (mulCeilS (t.m.get d1) (u.rad.get d2))

private def sumPairRad (t u : HTaylor5) : List (Fin 8 × Fin 8) → Nat
  | [] => 0
  | p :: ps => Nat.add (mulPairRad t u p.1 p.2) (sumPairRad t u ps)

/-- Compute all 8 degree coefficient radii for `mul t u`.
    Preserves exact zero degree-0 radius whenever either factor has exact zero constant term
    (crucial so `invOneAdd (sq x + sq y)` and `invNatAdd c0 y` satisfy `rad.d0 = 0`). -/
def mulRad (t u : HTaylor5) : Deg8 :=
  let d0Zero := (Nat.beq t.m.d0 0 && Nat.beq t.rad.d0 0) || (Nat.beq u.m.d0 0 && Nat.beq u.rad.d0 0)
  ⟨if d0Zero then 0 else Nat.add 1 (sumPairRad t u (degPairs 0)),
   Nat.add 1 (sumPairRad t u (degPairs 1)),
   Nat.add 1 (sumPairRad t u (degPairs 2)),
   Nat.add 1 (sumPairRad t u (degPairs 3)),
   Nat.add 1 (sumPairRad t u (degPairs 4)),
   Nat.add 1 (sumPairRad t u (degPairs 5)),
   Nat.add 1 (sumPairRad t u (degPairs 6)),
   Nat.add 1 (sumPairRad t u (degPairs 7))⟩

private lemma mulRad_get_pos (t u : HTaylor5) {d : Fin 8} (hd : d ≠ 0) :
    (mulRad t u).get d = 1 + sumPairRad t u (degPairs d) := by
  fin_cases d
  · exact absurd rfl hd
  all_goals rfl

private lemma mulRad_get_zero (t u : HTaylor5) :
    (mulRad t u).get 0 =
      if (Nat.beq t.m.d0 0 && Nat.beq t.rad.d0 0) || (Nat.beq u.m.d0 0 && Nat.beq u.rad.d0 0) then 0
      else 1 + sumPairRad t u (degPairs 0) := rfl

/-- Remainder bound `R_new` for `mul t u`, grouping the 28 tail terms by degree `8..14` plus the 3 `E` terms. -/
def mulRem (t u : HTaylor5) : Nat :=
  let lt1 := degL1Upper t 1; let lt2 := degL1Upper t 2; let lt3 := degL1Upper t 3
  let lt4 := degL1Upper t 4; let lt5 := degL1Upper t 5; let lt6 := degL1Upper t 6; let lt7 := degL1Upper t 7
  let lu1 := degL1Upper u 1; let lu2 := degL1Upper u 2; let lu3 := degL1Upper u 3
  let lu4 := degL1Upper u 4; let lu5 := degL1Upper u 5; let lu6 := degL1Upper u 6; let lu7 := degL1Upper u 7
  let s8  := Nat.add (Nat.mul lt1 lu7) (Nat.add (Nat.mul lt2 lu6) (Nat.add (Nat.mul lt3 lu5)
               (Nat.add (Nat.mul lt4 lu4) (Nat.add (Nat.mul lt5 lu3) (Nat.add (Nat.mul lt6 lu2) (Nat.mul lt7 lu1))))))
  let s9  := Nat.add (Nat.mul lt2 lu7) (Nat.add (Nat.mul lt3 lu6) (Nat.add (Nat.mul lt4 lu5)
               (Nat.add (Nat.mul lt5 lu4) (Nat.add (Nat.mul lt6 lu3) (Nat.mul lt7 lu2)))))
  let s10 := Nat.add (Nat.mul lt3 lu7) (Nat.add (Nat.mul lt4 lu6) (Nat.add (Nat.mul lt5 lu5)
               (Nat.add (Nat.mul lt6 lu4) (Nat.mul lt7 lu3))))
  let s11 := Nat.add (Nat.mul lt4 lu7) (Nat.add (Nat.mul lt5 lu6) (Nat.add (Nat.mul lt6 lu5) (Nat.mul lt7 lu4)))
  let s12 := Nat.add (Nat.mul lt5 lu7) (Nat.add (Nat.mul lt6 lu6) (Nat.mul lt7 lu5))
  let s13 := Nat.add (Nat.mul lt6 lu7) (Nat.mul lt7 lu6)
  let s14 := Nat.mul lt7 lu7
  let r1 := rPowS t.r 1; let r2 := rPowS t.r 2; let r3 := rPowS t.r 3
  let r4 := rPowS t.r 4; let r5 := rPowS t.r 5; let r6 := rPowS t.r 6
  let r8 := rPowS t.r 8
  let tTail := Nat.add (shiftCeilS s8)
    (Nat.add (mulCeilS (shiftCeilS s9) r1)
      (Nat.add (mulCeilS (shiftCeilS s10) r2)
        (Nat.add (mulCeilS (shiftCeilS s11) r3)
          (Nat.add (mulCeilS (shiftCeilS s12) r4)
            (Nat.add (mulCeilS (shiftCeilS s13) r5)
              (mulCeilS (shiftCeilS s14) r6))))))
  let tErr := Nat.add (mulCeilS t.R (polyAbsBound u))
    (Nat.add (mulCeilS (polyAbsBound t) u.R)
      (mulCeilS (mulCeilS t.R u.R) r8))
  Nat.add tTail tErr

/-- Fast SWAR Kronecker multiplication `t * u` in `HTaylor5`. -/
def mul (t u : HTaylor5) : HTaylor5 :=
  let r0 := normShiftDeg (mulDeg0 t.poly u.poly)
  let r1 := normShiftDeg (mulDeg1 t.poly u.poly)
  let r2 := normShiftDeg (mulDeg2 t.poly u.poly)
  let r3 := normShiftDeg (mulDeg3 t.poly u.poly)
  let r4 := normShiftDeg (mulDeg4 t.poly u.poly)
  let r5 := normShiftDeg (mulDeg5 t.poly u.poly)
  let r6 := normShiftDeg (mulDeg6 t.poly u.poly)
  let r7 := normShiftDeg (mulDeg7 t.poly u.poly)
  let mNew : Deg8 := ⟨r0.2, r1.2, r2.2, r3.2, r4.2, r5.2, r6.2, r7.2⟩
  { poly := ⟨r0.1.1, r0.1.2, r1.1.1, r1.1.2, r2.1.1, r2.1.2, r3.1.1, r3.1.2,
             r4.1.1, r4.1.2, r5.1.1, r5.1.2, r6.1.1, r6.1.2, r7.1.1, r7.1.2⟩
    m    := mNew
    rad  := mulRad t u
    R    := mulRem t u
    r    := t.r
    ok   := t.ok && u.ok && Nat.beq t.r u.r && mNew.allLe M_LIMIT }

private lemma mul_ok_left {t u : HTaylor5} (h : (mul t u).ok = true) : t.ok = true := by
  unfold mul at h; simp only [Bool.and_eq_true] at h; exact h.1.1.1

private lemma mul_ok_right {t u : HTaylor5} (h : (mul t u).ok = true) : u.ok = true := by
  unfold mul at h; simp only [Bool.and_eq_true] at h; exact h.1.1.2

private lemma mul_ok_m {t u : HTaylor5} (h : (mul t u).ok = true) : (mul t u).m.allLe M_LIMIT = true := by
  unfold mul at h ⊢; simp only [Bool.and_eq_true] at h; exact h.2

private lemma mul_R (t u : HTaylor5) : (mul t u).R = mulRem t u := rfl
private lemma mul_rad (t u : HTaylor5) : (mul t u).rad = mulRad t u := rfl
private lemma mul_r (t u : HTaylor5) : (mul t u).r = t.r := rfl

private lemma mul_deg_eq (t u : HTaylor5) (d : Fin 8) :
    (mul t u).poly.pos d = (normShiftDeg (mulDegRaw t.poly u.poly d)).1.1 ∧
    (mul t u).poly.neg d = (normShiftDeg (mulDegRaw t.poly u.poly d)).1.2 ∧
    (mul t u).m.get d = (normShiftDeg (mulDegRaw t.poly u.poly d)).2 := by
  fin_cases d <;> exact ⟨rfl, rfl, rfl⟩

/-- Specification invariant for an accumulated raw SWAR convolution pair. -/
private structure RawDegSpec (d : Nat) (th uh : HPoly5) (pn : Nat × Nat) (L : Nat)
    (ps : List (Fin 8 × Fin 8)) : Prop where
  p_lt : pn.1 < 2 ^ (N_SLOTS * W)
  n_lt : pn.2 < 2 ^ (N_SLOTS * W)
  p_supp : ∀ s, slot pn.1 s ≠ 0 → validSlot d s
  n_supp : ∀ s, slot pn.2 s ≠ 0 → validSlot d s
  l1_le : (∑ s ∈ Finset.range N_SLOTS, (slot pn.1 s + slot pn.2 s)) ≤ L
  real_eq : ∀ s, ((slot pn.1 s : ℝ) - (slot pn.2 s : ℝ)) =
    (ps.map fun p => ∑ i ∈ Finset.range (s + 1),
      ((slot (th.pos p.1) i : ℝ) - (slot (th.neg p.1) i : ℝ)) *
      ((slot (uh.pos p.2) (s - i) : ℝ) - (slot (uh.neg p.2) (s - i) : ℝ))).sum

private lemma mLimit_sq_lt_base : M_LIMIT * M_LIMIT < 2 ^ W := by
  have h1 : M_LIMIT * M_LIMIT ≤ 8 * (M_LIMIT * M_LIMIT) := Nat.le_mul_of_pos_left _ (by omega)
  exact lt_trans (lt_of_le_of_lt h1 eight_mul_mLimit_sq_lt_half)
    (by rw [W1, W]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))

private lemma k_mul_mLimit_sq_lt_base {k : Nat} (hk : k ≤ 8) : k * (M_LIMIT * M_LIMIT) < 2 ^ W := by
  have h1 : k * (M_LIMIT * M_LIMIT) ≤ 8 * (M_LIMIT * M_LIMIT) := Nat.mul_le_mul_right _ hk
  exact lt_trans (lt_of_le_of_lt h1 eight_mul_mLimit_sq_lt_half)
    (by rw [W1, W]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))

private lemma rawDegSpec_single {d : Nat} {th uh : HPoly5} {mt mu : Deg8}
    (htv : th.Valid mt) (huv : uh.Valid mu) (d1 d2 : Fin 8)
    (hd : d1.val + d2.val = d) (hle : d ≤ 7) :
    RawDegSpec d th uh (mulPair (th.pos d1) (th.neg d1) (uh.pos d2) (uh.neg d2))
      (1 * (M_LIMIT * M_LIMIT)) [(d1, d2)] := by
  have hm1 := le_trans (htv.l1_le d1) (htv.m_le d1)
  have hm2 := le_trans (huv.l1_le d2) (huv.m_le d2)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mulPair_spec (d1 := d1.val) (d2 := d2.val) (by omega)
    (htv.pos_lt d1) (htv.neg_lt d1) (huv.pos_lt d2) (huv.neg_lt d2)
    (htv.pos_supp d1) (htv.neg_supp d1) (huv.pos_supp d2) (huv.neg_supp d2)
    hm1 hm2 mLimit_sq_lt_base
  refine ⟨h1, h2, by rw [← hd]; exact h3, by rw [← hd]; exact h4, by simpa using h5, fun s => ?_⟩
  simpa using h6 s

private lemma rawDegSpec_add {d : Nat} {th uh : HPoly5} {pn1 pn2 : Nat × Nat}
    {k1 k2 : Nat} {ps1 ps2 : List (Fin 8 × Fin 8)}
    (h1 : RawDegSpec d th uh pn1 (k1 * (M_LIMIT * M_LIMIT)) ps1)
    (h2 : RawDegSpec d th uh pn2 (k2 * (M_LIMIT * M_LIMIT)) ps2)
    (hk : k1 + k2 ≤ 8) :
    RawDegSpec d th uh (addPair pn1 pn2) ((k1 + k2) * (M_LIMIT * M_LIMIT)) (ps1 ++ ps2) := by
  have hsum_lt : k1 * (M_LIMIT * M_LIMIT) + k2 * (M_LIMIT * M_LIMIT) < 2 ^ W := by
    rw [← add_mul]; exact k_mul_mLimit_sq_lt_base hk
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := addPair_spec
    h1.p_lt h1.n_lt h2.p_lt h2.n_lt h1.p_supp h1.n_supp h2.p_supp h2.n_supp h1.l1_le h2.l1_le hsum_lt
  refine ⟨a1, a2, a3, a4, by rwa [← add_mul] at a5, fun s => ?_⟩
  rw [a6 s, h1.real_eq s, h2.real_eq s, List.map_append, List.sum_append]

private lemma rawDegSpec_mulDegRaw {th uh : HPoly5} {mt mu : Deg8}
    (htv : th.Valid mt) (huv : uh.Valid mu) (d : Fin 8) :
    RawDegSpec d.val th uh (mulDegRaw th uh d) ((d.val + 1) * (M_LIMIT * M_LIMIT)) (degPairs d) := by
  have s := fun d1 d2 (hd : d1.val + d2.val = d.val) =>
    rawDegSpec_single (d := d.val) htv huv d1 d2 hd (by omega)
  fin_cases d
  · exact s 0 0 rfl
  · exact rawDegSpec_add (s 0 1 rfl) (s 1 0 rfl) (by omega)
  · exact rawDegSpec_add (rawDegSpec_add (s 0 2 rfl) (s 1 1 rfl) (by omega))
      (s 2 0 rfl) (by omega)
  · exact rawDegSpec_add (rawDegSpec_add (rawDegSpec_add
      (s 0 3 rfl) (s 1 2 rfl) (by omega))
      (s 2 1 rfl) (by omega)) (s 3 0 rfl) (by omega)
  · exact rawDegSpec_add (rawDegSpec_add (rawDegSpec_add (rawDegSpec_add
      (s 0 4 rfl) (s 1 3 rfl) (by omega))
      (s 2 2 rfl) (by omega)) (s 3 1 rfl) (by omega))
      (s 4 0 rfl) (by omega)
  · exact rawDegSpec_add (rawDegSpec_add (rawDegSpec_add (rawDegSpec_add (rawDegSpec_add
      (s 0 5 rfl) (s 1 4 rfl) (by omega))
      (s 2 3 rfl) (by omega)) (s 3 2 rfl) (by omega))
      (s 4 1 rfl) (by omega)) (s 5 0 rfl) (by omega)
  · exact rawDegSpec_add (rawDegSpec_add (rawDegSpec_add (rawDegSpec_add (rawDegSpec_add (rawDegSpec_add
      (s 0 6 rfl) (s 1 5 rfl) (by omega))
      (s 2 4 rfl) (by omega)) (s 3 3 rfl) (by omega))
      (s 4 2 rfl) (by omega)) (s 5 1 rfl) (by omega))
      (s 6 0 rfl) (by omega)
  · exact rawDegSpec_add (rawDegSpec_add (rawDegSpec_add (rawDegSpec_add (rawDegSpec_add (rawDegSpec_add (rawDegSpec_add
      (s 0 7 rfl) (s 1 6 rfl) (by omega))
      (s 2 5 rfl) (by omega)) (s 3 4 rfl) (by omega))
      (s 4 3 rfl) (by omega)) (s 5 2 rfl) (by omega))
      (s 6 1 rfl) (by omega)) (s 7 0 rfl) (by omega)

/-- Exact real convolution coefficient matching `degPairs d`. -/
private noncomputable def convCoeff (a b : Fin 8 → Nat → ℝ) (d : Fin 8) (s : Nat) : ℝ :=
  ((degPairs d).map fun p => ∑ i ∈ Finset.range (s + 1), a p.1 i * b p.2 (s - i)).sum

private lemma degPairs_sum_eq (d : Fin 8) :
    ∀ p ∈ degPairs d, p.1.val + p.2.val = d.val := by
  fin_cases d <;> decide

/-- Real-valued fiberwise diagonal sum lemma (parameterized by `n : Nat` to avoid unfolding `4096`). -/
private lemma sum_product_diag_real (n : Nat) (f g : Nat → ℝ)
    (hdiag : ∀ i j, f i ≠ 0 → g j ≠ 0 → i + j < n) :
    (∑ s ∈ Finset.range n, ∑ i ∈ Finset.range (s + 1), f i * g (s - i)) =
    (∑ i ∈ Finset.range n, f i) * (∑ j ∈ Finset.range n, g j) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  symm
  have hsub : ∑ p ∈ Finset.range n ×ˢ Finset.range n, f p.1 * g p.2 =
      ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 < n),
        f p.1 * g p.2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnp => ?_
    by_cases h1 : f p.1 = 0
    · simp [h1]
    · by_cases h2 : g p.2 = 0
      · simp [h2]
      · exact absurd (Finset.mem_filter.mpr ⟨hp, hdiag p.1 p.2 h1 h2⟩) hnp
  rw [hsub]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Nat × Nat => p.1 + p.2)
    (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs_lt : s < n := Finset.mem_range.mp hs
  symm
  refine Finset.sum_bij (fun i _ => (i, s - i)) ?_ ?_ ?_ ?_
  · intro i hi
    have hi_le : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  · intro i₁ _ i₂ _ h; exact congrArg Prod.fst h
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    refine ⟨p.1, Finset.mem_range.mpr (by omega), ?_⟩
    exact Prod.ext rfl (by omega)
  · intro i _; rfl

private lemma convPair_poly_eq {a b : Fin 8 → Nat → ℝ} {d1 d2 : Fin 8}
    (hd : d1.val + d2.val ≤ 7)
    (ha_supp : ∀ s, ¬ validSlot d1.val s → a d1 s = 0)
    (hb_supp : ∀ s, ¬ validSlot d2.val s → b d2 s = 0)
    (x : Fin 5 → ℝ) :
    (∑ s ∈ Finset.range N_SLOTS,
      (∑ i ∈ Finset.range (s + 1), a d1 i * b d2 (s - i)) * monom (d1.val + d2.val) s x) =
    (∑ i ∈ Finset.range N_SLOTS, a d1 i * monom d1.val i x) *
    (∑ j ∈ Finset.range N_SLOTS, b d2 j * monom d2.val j x) := by
  have hterm : ∀ s ∈ Finset.range N_SLOTS,
      (∑ i ∈ Finset.range (s + 1), a d1 i * b d2 (s - i)) * monom (d1.val + d2.val) s x =
      ∑ i ∈ Finset.range (s + 1), (a d1 i * monom d1.val i x) * (b d2 (s - i) * monom d2.val (s - i) x) := by
    intro s _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    by_cases h1 : validSlot d1.val i
    · by_cases h2 : validSlot d2.val (s - i)
      · have hi_le : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hm := monom_add hd h1 h2 x
        rw [Nat.add_sub_of_le hi_le] at hm
        rw [hm]; ring
      · rw [hb_supp (s - i) h2]; ring
    · rw [ha_supp i h1]; ring
  rw [Finset.sum_congr rfl hterm]
  refine sum_product_diag_real N_SLOTS
    (fun i => a d1 i * monom d1.val i x) (fun j => b d2 j * monom d2.val j x) fun i j hi hj => ?_
  have h1 : validSlot d1.val i := by
    by_contra hnv; exact hi (by rw [ha_supp i hnv, zero_mul])
  have h2 : validSlot d2.val j := by
    by_contra hnv; exact hj (by rw [hb_supp j hnv, zero_mul])
  exact (validSlot_add hd h1 h2).1.1

private lemma convPair_err {t u : HTaylor5} {r_real : ℝ} {f g : (Fin 5 → ℝ) → ℝ}
    {a b : Fin 8 → Nat → ℝ} (ht : SoundWith t r_real f a) (hu : SoundWith u r_real g b)
    (d1 d2 : Fin 8) {s : Nat} (hs : s < N_SLOTS) :
    |∑ i ∈ Finset.range (s + 1),
      (a d1 i * b d2 (s - i) - signedSlot t d1 i * signedSlot u d2 (s - i))| ≤
      (mulPairRad t u d1 d2 : ℝ) / S_REAL := by
  have hsplit : ∀ i, a d1 i * b d2 (s - i) - signedSlot t d1 i * signedSlot u d2 (s - i) =
      (a d1 i - signedSlot t d1 i) * b d2 (s - i) +
      signedSlot t d1 i * (b d2 (s - i) - signedSlot u d2 (s - i)) := fun i => by ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hbound_t : ∀ i, |a d1 i - signedSlot t d1 i| ≤ (t.rad.get d1 : ℝ) / S_REAL := by
    intro i
    by_cases hv : validSlot d1.val i
    · exact ht.coeff_bound d1 i hv
    · have hp0 : slot (t.poly.pos d1) i = 0 := by
        by_contra hne; exact hv (ht.valid.pos_supp d1 i hne)
      have hn0 : slot (t.poly.neg d1) i = 0 := by
        by_contra hne; exact hv (ht.valid.neg_supp d1 i hne)
      rw [ht.a_supp d1 i hv, signedSlot, hp0, hn0]
      simp [div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le]
  have hbound_u : ∀ j, |b d2 j - signedSlot u d2 j| ≤ (u.rad.get d2 : ℝ) / S_REAL := by
    intro j
    by_cases hv : validSlot d2.val j
    · exact hu.coeff_bound d2 j hv
    · have hp0 : slot (u.poly.pos d2) j = 0 := by
        by_contra hne; exact hv (hu.valid.pos_supp d2 j hne)
      have hn0 : slot (u.poly.neg d2) j = 0 := by
        by_contra hne; exact hv (hu.valid.neg_supp d2 j hne)
      rw [hu.a_supp d2 j hv, signedSlot, hp0, hn0]
      simp [div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le]
  have h1 : |∑ i ∈ Finset.range (s + 1), (a d1 i - signedSlot t d1 i) * b d2 (s - i)| ≤
      (mulCeilS (t.rad.get d1) (degL1Upper u d2) : ℝ) / S_REAL := by
    have hsum_b : (∑ i ∈ Finset.range (s + 1), |b d2 (s - i)|) ≤ (degL1Upper u d2 : ℝ) / S_REAL := by
      have hrev : (∑ i ∈ Finset.range (s + 1), |b d2 (s - i)|) =
          ∑ j ∈ Finset.range (s + 1), |b d2 j| := by
        refine Finset.sum_bij (fun i _ => s - i) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
        · intro i1 hi1 i2 hi2 heq
          rw [Finset.mem_range] at hi1 hi2; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨s - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i _; rfl
      rw [hrev]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega : s + 1 ≤ N_SLOTS)) (fun _ _ _ => abs_nonneg _))
        (hu.sum_abs_a_le d2)
    calc |∑ i ∈ Finset.range (s + 1), (a d1 i - signedSlot t d1 i) * b d2 (s - i)|
        ≤ ∑ i ∈ Finset.range (s + 1), |(a d1 i - signedSlot t d1 i) * b d2 (s - i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (s + 1), ((t.rad.get d1 : ℝ) / S_REAL) * |b d2 (s - i)| := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hbound_t i) (abs_nonneg _)
      _ = ((t.rad.get d1 : ℝ) / S_REAL) * ∑ i ∈ Finset.range (s + 1), |b d2 (s - i)| := by
          rw [← Finset.mul_sum]
      _ ≤ ((t.rad.get d1 : ℝ) / S_REAL) * ((degL1Upper u d2 : ℝ) / S_REAL) :=
          mul_le_mul_of_nonneg_left hsum_b (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le)
      _ ≤ (mulCeilS (t.rad.get d1) (degL1Upper u d2) : ℝ) / S_REAL := mulCeilS_spec _ _
  have h2 : |∑ i ∈ Finset.range (s + 1), signedSlot t d1 i * (b d2 (s - i) - signedSlot u d2 (s - i))| ≤
      (mulCeilS (t.m.get d1) (u.rad.get d2) : ℝ) / S_REAL := by
    have hsum_t : (∑ i ∈ Finset.range (s + 1), |signedSlot t d1 i|) ≤ (t.m.get d1 : ℝ) / S_REAL := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega : s + 1 ≤ N_SLOTS)) (fun _ _ _ => abs_nonneg _)) ?_
      have hpt : ∀ i, |signedSlot t d1 i| ≤
          ((slot (t.poly.pos d1) i : ℝ) + (slot (t.poly.neg d1) i : ℝ)) / S_REAL := by
        intro i
        rw [signedSlot, abs_div, abs_of_pos S_REAL_pos]
        refine div_le_div_of_nonneg_right ?_ S_REAL_pos.le
        calc |(slot (t.poly.pos d1) i : ℝ) - (slot (t.poly.neg d1) i : ℝ)|
            ≤ |(slot (t.poly.pos d1) i : ℝ)| + |(slot (t.poly.neg d1) i : ℝ)| := abs_sub _ _
          _ = (slot (t.poly.pos d1) i : ℝ) + (slot (t.poly.neg d1) i : ℝ) := by
              rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
      calc ∑ i ∈ Finset.range N_SLOTS, |signedSlot t d1 i|
          ≤ ∑ i ∈ Finset.range N_SLOTS,
              ((slot (t.poly.pos d1) i : ℝ) + (slot (t.poly.neg d1) i : ℝ)) / S_REAL :=
            Finset.sum_le_sum fun i _ => hpt i
        _ = (∑ i ∈ Finset.range N_SLOTS,
              ((slot (t.poly.pos d1) i : ℝ) + (slot (t.poly.neg d1) i : ℝ))) / S_REAL := by
            rw [Finset.sum_div]
        _ ≤ (t.m.get d1 : ℝ) / S_REAL :=
            div_le_div_of_nonneg_right (by exact_mod_cast ht.valid.l1_le d1) S_REAL_pos.le
    calc |∑ i ∈ Finset.range (s + 1), signedSlot t d1 i * (b d2 (s - i) - signedSlot u d2 (s - i))|
        ≤ ∑ i ∈ Finset.range (s + 1), |signedSlot t d1 i * (b d2 (s - i) - signedSlot u d2 (s - i))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (s + 1), |signedSlot t d1 i| * ((u.rad.get d2 : ℝ) / S_REAL) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbound_u (s - i)) (abs_nonneg _)
      _ = (∑ i ∈ Finset.range (s + 1), |signedSlot t d1 i|) * ((u.rad.get d2 : ℝ) / S_REAL) := by
          rw [← Finset.sum_mul]
      _ ≤ ((t.m.get d1 : ℝ) / S_REAL) * ((u.rad.get d2 : ℝ) / S_REAL) :=
          mul_le_mul_of_nonneg_right hsum_t (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le)
      _ ≤ (mulCeilS (t.m.get d1) (u.rad.get d2) : ℝ) / S_REAL := mulCeilS_spec _ _
  calc |∑ i ∈ Finset.range (s + 1), (a d1 i - signedSlot t d1 i) * b d2 (s - i) +
        ∑ i ∈ Finset.range (s + 1), signedSlot t d1 i * (b d2 (s - i) - signedSlot u d2 (s - i))|
      ≤ |∑ i ∈ Finset.range (s + 1), (a d1 i - signedSlot t d1 i) * b d2 (s - i)| +
        |∑ i ∈ Finset.range (s + 1), signedSlot t d1 i * (b d2 (s - i) - signedSlot u d2 (s - i))| :=
        abs_add_le _ _
    _ ≤ (mulCeilS (t.rad.get d1) (degL1Upper u d2) : ℝ) / S_REAL +
        (mulCeilS (t.m.get d1) (u.rad.get d2) : ℝ) / S_REAL := add_le_add h1 h2
    _ = (mulPairRad t u d1 d2 : ℝ) / S_REAL := by
        simp only [mulPairRad, nat_add_eq, Nat.cast_add, add_div]

private lemma sumPairRad_err {t u : HTaylor5} {r_real : ℝ} {f g : (Fin 5 → ℝ) → ℝ}
    {a b : Fin 8 → Nat → ℝ} (ht : SoundWith t r_real f a) (hu : SoundWith u r_real g b)
    {s : Nat} (hs : s < N_SLOTS) :
    ∀ ps : List (Fin 8 × Fin 8),
      |(ps.map fun p => ∑ i ∈ Finset.range (s + 1), a p.1 i * b p.2 (s - i)).sum -
       (ps.map fun p => ∑ i ∈ Finset.range (s + 1), signedSlot t p.1 i * signedSlot u p.2 (s - i)).sum|
        ≤ (sumPairRad t u ps : ℝ) / S_REAL := by
  intro ps
  induction ps with
  | nil => simp [sumPairRad]
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, sumPairRad, nat_add_eq, Nat.cast_add, add_div]
    have hre : (∑ i ∈ Finset.range (s + 1), a p.1 i * b p.2 (s - i) +
          (ps.map fun q => ∑ i ∈ Finset.range (s + 1), a q.1 i * b q.2 (s - i)).sum) -
        (∑ i ∈ Finset.range (s + 1), signedSlot t p.1 i * signedSlot u p.2 (s - i) +
          (ps.map fun q => ∑ i ∈ Finset.range (s + 1), signedSlot t q.1 i * signedSlot u q.2 (s - i)).sum) =
        (∑ i ∈ Finset.range (s + 1), (a p.1 i * b p.2 (s - i) - signedSlot t p.1 i * signedSlot u p.2 (s - i))) +
        ((ps.map fun q => ∑ i ∈ Finset.range (s + 1), a q.1 i * b q.2 (s - i)).sum -
         (ps.map fun q => ∑ i ∈ Finset.range (s + 1), signedSlot t q.1 i * signedSlot u q.2 (s - i)).sum) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hre]
    exact le_trans (abs_add_le _ _) (add_le_add (convPair_err ht hu p.1 p.2 hs) ih)

private lemma list_sum_div (l : List ℝ) (c : ℝ) : l.sum / c = (l.map (· / c)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [add_div, ih]

/-- Abstract algebraic remainder bound for `mul t u` (decoupled from `Finset.range N_SLOTS`). -/
private lemma mul_rem_bound_aux {t u : HTaylor5} {r_real nx fx gx : ℝ}
    {Pa Pb : Fin 8 → ℝ}
    (hr0 : 0 ≤ r_real) (hr : r_real ≤ (t.r : ℝ) / S_REAL)
    (hnx_nn : 0 ≤ nx) (hnx : nx ≤ r_real)
    (hPa_deg : ∀ d : Fin 8, |Pa d| ≤ (degL1Upper t d : ℝ) / S_REAL * nx ^ d.val)
    (hPb_deg : ∀ d : Fin 8, |Pb d| ≤ (degL1Upper u d : ℝ) / S_REAL * nx ^ d.val)
    (hPA_bd : |∑ d : Fin 8, Pa d| ≤ (polyAbsBound t : ℝ) / S_REAL)
    (hPB_bd : |∑ d : Fin 8, Pb d| ≤ (polyAbsBound u : ℝ) / S_REAL)
    (hEa_bd : |fx - ∑ d : Fin 8, Pa d| ≤ (t.R : ℝ) / S_REAL * nx ^ 8)
    (hEb_bd : |gx - ∑ d : Fin 8, Pb d| ≤ (u.R : ℝ) / S_REAL * nx ^ 8) :
    |fx * gx - ∑ d : Fin 8, ((degPairs d).map fun p => Pa p.1 * Pb p.2).sum| ≤
      (mulRem t u : ℝ) / S_REAL * nx ^ 8 := by
  set PA := ∑ d : Fin 8, Pa d
  set PB := ∑ d : Fin 8, Pb d
  set Ea := fx - PA
  set Eb := gx - PB
  have hconv_sum : (∑ d : Fin 8, ((degPairs d).map fun p => Pa p.1 * Pb p.2).sum) =
      Pa 0 * Pb 0 +
      (Pa 0 * Pb 1 + Pa 1 * Pb 0) +
      (Pa 0 * Pb 2 + Pa 1 * Pb 1 + Pa 2 * Pb 0) +
      (Pa 0 * Pb 3 + Pa 1 * Pb 2 + Pa 2 * Pb 1 + Pa 3 * Pb 0) +
      (Pa 0 * Pb 4 + Pa 1 * Pb 3 + Pa 2 * Pb 2 + Pa 3 * Pb 1 + Pa 4 * Pb 0) +
      (Pa 0 * Pb 5 + Pa 1 * Pb 4 + Pa 2 * Pb 3 + Pa 3 * Pb 2 + Pa 4 * Pb 1 + Pa 5 * Pb 0) +
      (Pa 0 * Pb 6 + Pa 1 * Pb 5 + Pa 2 * Pb 4 + Pa 3 * Pb 3 + Pa 4 * Pb 2 + Pa 5 * Pb 1 + Pa 6 * Pb 0) +
      (Pa 0 * Pb 7 + Pa 1 * Pb 6 + Pa 2 * Pb 5 + Pa 3 * Pb 4 + Pa 4 * Pb 3 + Pa 5 * Pb 2 + Pa 6 * Pb 1 + Pa 7 * Pb 0) := by
    rw [Fin.sum_univ_eight]
    simp only [degPairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ring
  have hPA_exp : PA = Pa 0 + Pa 1 + Pa 2 + Pa 3 + Pa 4 + Pa 5 + Pa 6 + Pa 7 := by
    dsimp only [PA]; rw [Fin.sum_univ_eight]
  have hPB_exp : PB = Pb 0 + Pb 1 + Pb 2 + Pb 3 + Pb 4 + Pb 5 + Pb 6 + Pb 7 := by
    dsimp only [PB]; rw [Fin.sum_univ_eight]
  set T8  := Pa 1 * Pb 7 + Pa 2 * Pb 6 + Pa 3 * Pb 5 + Pa 4 * Pb 4 + Pa 5 * Pb 3 + Pa 6 * Pb 2 + Pa 7 * Pb 1
  set T9  := Pa 2 * Pb 7 + Pa 3 * Pb 6 + Pa 4 * Pb 5 + Pa 5 * Pb 4 + Pa 6 * Pb 3 + Pa 7 * Pb 2
  set T10 := Pa 3 * Pb 7 + Pa 4 * Pb 6 + Pa 5 * Pb 5 + Pa 6 * Pb 4 + Pa 7 * Pb 3
  set T11 := Pa 4 * Pb 7 + Pa 5 * Pb 6 + Pa 6 * Pb 5 + Pa 7 * Pb 4
  set T12 := Pa 5 * Pb 7 + Pa 6 * Pb 6 + Pa 7 * Pb 5
  set T13 := Pa 6 * Pb 7 + Pa 7 * Pb 6
  set T14 := Pa 7 * Pb 7
  have hdiff : fx * gx - ∑ d : Fin 8, ((degPairs d).map fun p => Pa p.1 * Pb p.2).sum =
      (T8 + T9 + T10 + T11 + T12 + T13 + T14) + (Ea * PB + PA * Eb + Ea * Eb) := by
    have hf : fx = PA + Ea := by dsimp only [Ea]; ring
    have hg : gx = PB + Eb := by dsimp only [Eb]; ring
    rw [hf, hg, hconv_sum, hPA_exp, hPB_exp]
    dsimp only [T8, T9, T10, T11, T12, T13, T14]; ring
  have hpair_bd : ∀ (i j : Fin 8) (k : Nat), i.val + j.val = 8 + k →
      |Pa i * Pb j| ≤ ((degL1Upper t i * degL1Upper u j : Nat) : ℝ) / (S_REAL * S_REAL) *
        r_real ^ k * nx ^ 8 := by
    intro i j k hijk
    rw [abs_mul]
    have hpow : nx ^ i.val * nx ^ j.val ≤ r_real ^ k * nx ^ 8 := by
      rw [← pow_add, hijk, pow_add, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnx_nn hnx k) (pow_nonneg hnx_nn 8)
    calc |Pa i| * |Pb j|
        ≤ ((degL1Upper t i : ℝ) / S_REAL * nx ^ i.val) *
          ((degL1Upper u j : ℝ) / S_REAL * nx ^ j.val) :=
          mul_le_mul (hPa_deg i) (hPb_deg j) (abs_nonneg _)
            (mul_nonneg (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le) (pow_nonneg hnx_nn _))
      _ = ((degL1Upper t i * degL1Upper u j : Nat) : ℝ) / (S_REAL * S_REAL) *
          (nx ^ i.val * nx ^ j.val) := by push_cast; ring
      _ ≤ ((degL1Upper t i * degL1Upper u j : Nat) : ℝ) / (S_REAL * S_REAL) *
          (r_real ^ k * nx ^ 8) :=
          mul_le_mul_of_nonneg_left hpow (div_nonneg (Nat.cast_nonneg _) (mul_pos S_REAL_pos S_REAL_pos).le)
      _ = ((degL1Upper t i * degL1Upper u j : Nat) : ℝ) / (S_REAL * S_REAL) *
          r_real ^ k * nx ^ 8 := by ring
  have hbucket : ∀ (sNat k : Nat),
      ((sNat : ℝ) / (S_REAL * S_REAL)) * r_real ^ k ≤
      (mulCeilS (shiftCeilS sNat) (rPowS t.r k) : ℝ) / S_REAL := fun sNat k => by
    calc ((sNat : ℝ) / (S_REAL * S_REAL)) * r_real ^ k
        ≤ ((shiftCeilS sNat : ℝ) / S_REAL) * ((rPowS t.r k : ℝ) / S_REAL) :=
          mul_le_mul (shiftCeilS_spec sNat) (rPowS_spec hr0 hr k)
            (pow_nonneg hr0 k) (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le)
      _ ≤ (mulCeilS (shiftCeilS sNat) (rPowS t.r k) : ℝ) / S_REAL := mulCeilS_spec _ _
  set lt1 := degL1Upper t 1; set lt2 := degL1Upper t 2; set lt3 := degL1Upper t 3
  set lt4 := degL1Upper t 4; set lt5 := degL1Upper t 5; set lt6 := degL1Upper t 6; set lt7 := degL1Upper t 7
  set lu1 := degL1Upper u 1; set lu2 := degL1Upper u 2; set lu3 := degL1Upper u 3
  set lu4 := degL1Upper u 4; set lu5 := degL1Upper u 5; set lu6 := degL1Upper u 6; set lu7 := degL1Upper u 7
  set s8  := lt1 * lu7 + (lt2 * lu6 + (lt3 * lu5 + (lt4 * lu4 + (lt5 * lu3 + (lt6 * lu2 + lt7 * lu1)))))
  set s9  := lt2 * lu7 + (lt3 * lu6 + (lt4 * lu5 + (lt5 * lu4 + (lt6 * lu3 + lt7 * lu2))))
  set s10 := lt3 * lu7 + (lt4 * lu6 + (lt5 * lu5 + (lt6 * lu4 + lt7 * lu3)))
  set s11 := lt4 * lu7 + (lt5 * lu6 + (lt6 * lu5 + lt7 * lu4))
  set s12 := lt5 * lu7 + (lt6 * lu6 + lt7 * lu5)
  set s13 := lt6 * lu7 + lt7 * lu6
  set s14 := lt7 * lu7
  have hT8 : |T8| ≤ (shiftCeilS s8 : ℝ) / S_REAL * nx ^ 8 := by
    have h1 := hpair_bd 1 7 0 rfl; have h2 := hpair_bd 2 6 0 rfl; have h3 := hpair_bd 3 5 0 rfl
    have h4 := hpair_bd 4 4 0 rfl; have h5 := hpair_bd 5 3 0 rfl; have h6 := hpair_bd 6 2 0 rfl
    have h7 := hpair_bd 7 1 0 rfl
    have hsum : |T8| ≤ (s8 : ℝ) / (S_REAL * S_REAL) * nx ^ 8 := by
      have htri : |T8| ≤ |Pa 1 * Pb 7| + |Pa 2 * Pb 6| + |Pa 3 * Pb 5| +
          |Pa 4 * Pb 4| + |Pa 5 * Pb 3| + |Pa 6 * Pb 2| + |Pa 7 * Pb 1| := by
        dsimp only [T8]
        linarith [abs_add_le (Pa 1 * Pb 7 + Pa 2 * Pb 6 + Pa 3 * Pb 5 + Pa 4 * Pb 4 + Pa 5 * Pb 3 + Pa 6 * Pb 2) (Pa 7 * Pb 1),
          abs_add_le (Pa 1 * Pb 7 + Pa 2 * Pb 6 + Pa 3 * Pb 5 + Pa 4 * Pb 4 + Pa 5 * Pb 3) (Pa 6 * Pb 2),
          abs_add_le (Pa 1 * Pb 7 + Pa 2 * Pb 6 + Pa 3 * Pb 5 + Pa 4 * Pb 4) (Pa 5 * Pb 3),
          abs_add_le (Pa 1 * Pb 7 + Pa 2 * Pb 6 + Pa 3 * Pb 5) (Pa 4 * Pb 4),
          abs_add_le (Pa 1 * Pb 7 + Pa 2 * Pb 6) (Pa 3 * Pb 5),
          abs_add_le (Pa 1 * Pb 7) (Pa 2 * Pb 6)]
      have heq : (s8 : ℝ) / (S_REAL * S_REAL) * nx ^ 8 =
          ((lt1 * lu7 : Nat) : ℝ) / (S_REAL * S_REAL) * r_real ^ 0 * nx ^ 8 +
          ((lt2 * lu6 : Nat) : ℝ) / (S_REAL * S_REAL) * r_real ^ 0 * nx ^ 8 +
          ((lt3 * lu5 : Nat) : ℝ) / (S_REAL * S_REAL) * r_real ^ 0 * nx ^ 8 +
          ((lt4 * lu4 : Nat) : ℝ) / (S_REAL * S_REAL) * r_real ^ 0 * nx ^ 8 +
          ((lt5 * lu3 : Nat) : ℝ) / (S_REAL * S_REAL) * r_real ^ 0 * nx ^ 8 +
          ((lt6 * lu2 : Nat) : ℝ) / (S_REAL * S_REAL) * r_real ^ 0 * nx ^ 8 +
          ((lt7 * lu1 : Nat) : ℝ) / (S_REAL * S_REAL) * r_real ^ 0 * nx ^ 8 := by
        dsimp only [s8]; push_cast; ring
      rw [heq]; linarith
    exact le_trans hsum (mul_le_mul_of_nonneg_right (shiftCeilS_spec s8) (pow_nonneg hnx_nn 8))
  have hT9 : |T9| ≤ (mulCeilS (shiftCeilS s9) (rPowS t.r 1) : ℝ) / S_REAL * nx ^ 8 := by
    have h1 := hpair_bd 2 7 1 rfl; have h2 := hpair_bd 3 6 1 rfl; have h3 := hpair_bd 4 5 1 rfl
    have h4 := hpair_bd 5 4 1 rfl; have h5 := hpair_bd 6 3 1 rfl; have h6 := hpair_bd 7 2 1 rfl
    have hsum : |T9| ≤ ((s9 : ℝ) / (S_REAL * S_REAL) * r_real ^ 1) * nx ^ 8 := by
      have htri : |T9| ≤ |Pa 2 * Pb 7| + |Pa 3 * Pb 6| + |Pa 4 * Pb 5| +
          |Pa 5 * Pb 4| + |Pa 6 * Pb 3| + |Pa 7 * Pb 2| := by
        dsimp only [T9]
        linarith [abs_add_le (Pa 2 * Pb 7 + Pa 3 * Pb 6 + Pa 4 * Pb 5 + Pa 5 * Pb 4 + Pa 6 * Pb 3) (Pa 7 * Pb 2),
          abs_add_le (Pa 2 * Pb 7 + Pa 3 * Pb 6 + Pa 4 * Pb 5 + Pa 5 * Pb 4) (Pa 6 * Pb 3),
          abs_add_le (Pa 2 * Pb 7 + Pa 3 * Pb 6 + Pa 4 * Pb 5) (Pa 5 * Pb 4),
          abs_add_le (Pa 2 * Pb 7 + Pa 3 * Pb 6) (Pa 4 * Pb 5),
          abs_add_le (Pa 2 * Pb 7) (Pa 3 * Pb 6)]
      have heq : ((s9 : ℝ) / (S_REAL * S_REAL) * r_real ^ 1) * nx ^ 8 =
          ((lt2 * lu7 : Nat) : ℝ) / (S_REAL * S_REAL) * r_real ^ 1 * nx ^ 8 +
          ((lt3 * lu6 : Nat) : ℝ) / (S_REAL * S_REAL) * r_real ^ 1 * nx ^ 8 +
          ((lt4 * lu5 : Nat) : ℝ) / (S_REAL * S_REAL) * r_real ^ 1 * nx ^ 8 +
          ((lt5 * lu4 : Nat) : ℝ) / (S_REAL * S_REAL) * r_real ^ 1 * nx ^ 8 +
          ((lt6 * lu3 : Nat) : ℝ) / (S_REAL * S_REAL) * r_real ^ 1 * nx ^ 8 +
          ((lt7 * lu2 : Nat) : ℝ) / (S_REAL * S_REAL) * r_real ^ 1 * nx ^ 8 := by
        dsimp only [s9]; push_cast; ring
      rw [heq]; linarith
    exact le_trans hsum (mul_le_mul_of_nonneg_right (hbucket s9 1) (pow_nonneg hnx_nn 8))
  have hT10 : |T10| ≤ (mulCeilS (shiftCeilS s10) (rPowS t.r 2) : ℝ) / S_REAL * nx ^ 8 := by
    have h1 := hpair_bd 3 7 2 rfl; have h2 := hpair_bd 4 6 2 rfl; have h3 := hpair_bd 5 5 2 rfl
    have h4 := hpair_bd 6 4 2 rfl; have h5 := hpair_bd 7 3 2 rfl
    have hsum : |T10| ≤ ((s10 : ℝ) / (S_REAL * S_REAL) * r_real ^ 2) * nx ^ 8 := by
      have htri : |T10| ≤ |Pa 3 * Pb 7| + |Pa 4 * Pb 6| + |Pa 5 * Pb 5| +
          |Pa 6 * Pb 4| + |Pa 7 * Pb 3| := by
        dsimp only [T10]
        linarith [abs_add_le (Pa 3 * Pb 7 + Pa 4 * Pb 6 + Pa 5 * Pb 5 + Pa 6 * Pb 4) (Pa 7 * Pb 3),
          abs_add_le (Pa 3 * Pb 7 + Pa 4 * Pb 6 + Pa 5 * Pb 5) (Pa 6 * Pb 4),
          abs_add_le (Pa 3 * Pb 7 + Pa 4 * Pb 6) (Pa 5 * Pb 5),
          abs_add_le (Pa 3 * Pb 7) (Pa 4 * Pb 6)]
      have heq : ((s10 : ℝ) / (S_REAL * S_REAL) * r_real ^ 2) * nx ^ 8 =
          ((lt3 * lu7 : Nat) : ℝ) / (S_REAL * S_REAL) * r_real ^ 2 * nx ^ 8 +
          ((lt4 * lu6 : Nat) : ℝ) / (S_REAL * S_REAL) * r_real ^ 2 * nx ^ 8 +
          ((lt5 * lu5 : Nat) : ℝ) / (S_REAL * S_REAL) * r_real ^ 2 * nx ^ 8 +
          ((lt6 * lu4 : Nat) : ℝ) / (S_REAL * S_REAL) * r_real ^ 2 * nx ^ 8 +
          ((lt7 * lu3 : Nat) : ℝ) / (S_REAL * S_REAL) * r_real ^ 2 * nx ^ 8 := by
        dsimp only [s10]; push_cast; ring
      rw [heq]; linarith
    exact le_trans hsum (mul_le_mul_of_nonneg_right (hbucket s10 2) (pow_nonneg hnx_nn 8))
  have hT11 : |T11| ≤ (mulCeilS (shiftCeilS s11) (rPowS t.r 3) : ℝ) / S_REAL * nx ^ 8 := by
    have h1 := hpair_bd 4 7 3 rfl; have h2 := hpair_bd 5 6 3 rfl; have h3 := hpair_bd 6 5 3 rfl
    have h4 := hpair_bd 7 4 3 rfl
    have hsum : |T11| ≤ ((s11 : ℝ) / (S_REAL * S_REAL) * r_real ^ 3) * nx ^ 8 := by
      have htri : |T11| ≤ |Pa 4 * Pb 7| + |Pa 5 * Pb 6| + |Pa 6 * Pb 5| + |Pa 7 * Pb 4| := by
        dsimp only [T11]
        linarith [abs_add_le (Pa 4 * Pb 7 + Pa 5 * Pb 6 + Pa 6 * Pb 5) (Pa 7 * Pb 4),
          abs_add_le (Pa 4 * Pb 7 + Pa 5 * Pb 6) (Pa 6 * Pb 5),
          abs_add_le (Pa 4 * Pb 7) (Pa 5 * Pb 6)]
      have heq : ((s11 : ℝ) / (S_REAL * S_REAL) * r_real ^ 3) * nx ^ 8 =
          ((lt4 * lu7 : Nat) : ℝ) / (S_REAL * S_REAL) * r_real ^ 3 * nx ^ 8 +
          ((lt5 * lu6 : Nat) : ℝ) / (S_REAL * S_REAL) * r_real ^ 3 * nx ^ 8 +
          ((lt6 * lu5 : Nat) : ℝ) / (S_REAL * S_REAL) * r_real ^ 3 * nx ^ 8 +
          ((lt7 * lu4 : Nat) : ℝ) / (S_REAL * S_REAL) * r_real ^ 3 * nx ^ 8 := by
        dsimp only [s11]; push_cast; ring
      rw [heq]; linarith
    exact le_trans hsum (mul_le_mul_of_nonneg_right (hbucket s11 3) (pow_nonneg hnx_nn 8))
  have hT12 : |T12| ≤ (mulCeilS (shiftCeilS s12) (rPowS t.r 4) : ℝ) / S_REAL * nx ^ 8 := by
    have h1 := hpair_bd 5 7 4 rfl; have h2 := hpair_bd 6 6 4 rfl; have h3 := hpair_bd 7 5 4 rfl
    have hsum : |T12| ≤ ((s12 : ℝ) / (S_REAL * S_REAL) * r_real ^ 4) * nx ^ 8 := by
      have htri : |T12| ≤ |Pa 5 * Pb 7| + |Pa 6 * Pb 6| + |Pa 7 * Pb 5| := by
        dsimp only [T12]
        linarith [abs_add_le (Pa 5 * Pb 7 + Pa 6 * Pb 6) (Pa 7 * Pb 5), abs_add_le (Pa 5 * Pb 7) (Pa 6 * Pb 6)]
      have heq : ((s12 : ℝ) / (S_REAL * S_REAL) * r_real ^ 4) * nx ^ 8 =
          ((lt5 * lu7 : Nat) : ℝ) / (S_REAL * S_REAL) * r_real ^ 4 * nx ^ 8 +
          ((lt6 * lu6 : Nat) : ℝ) / (S_REAL * S_REAL) * r_real ^ 4 * nx ^ 8 +
          ((lt7 * lu5 : Nat) : ℝ) / (S_REAL * S_REAL) * r_real ^ 4 * nx ^ 8 := by
        dsimp only [s12]; push_cast; ring
      rw [heq]; linarith
    exact le_trans hsum (mul_le_mul_of_nonneg_right (hbucket s12 4) (pow_nonneg hnx_nn 8))
  have hT13 : |T13| ≤ (mulCeilS (shiftCeilS s13) (rPowS t.r 5) : ℝ) / S_REAL * nx ^ 8 := by
    have h1 := hpair_bd 6 7 5 rfl; have h2 := hpair_bd 7 6 5 rfl
    have hsum : |T13| ≤ ((s13 : ℝ) / (S_REAL * S_REAL) * r_real ^ 5) * nx ^ 8 := by
      have htri : |T13| ≤ |Pa 6 * Pb 7| + |Pa 7 * Pb 6| := abs_add_le _ _
      have heq : ((s13 : ℝ) / (S_REAL * S_REAL) * r_real ^ 5) * nx ^ 8 =
          ((lt6 * lu7 : Nat) : ℝ) / (S_REAL * S_REAL) * r_real ^ 5 * nx ^ 8 +
          ((lt7 * lu6 : Nat) : ℝ) / (S_REAL * S_REAL) * r_real ^ 5 * nx ^ 8 := by
        dsimp only [s13]; push_cast; ring
      rw [heq]; linarith
    exact le_trans hsum (mul_le_mul_of_nonneg_right (hbucket s13 5) (pow_nonneg hnx_nn 8))
  have hT14 : |T14| ≤ (mulCeilS (shiftCeilS s14) (rPowS t.r 6) : ℝ) / S_REAL * nx ^ 8 :=
    le_trans (hpair_bd 7 7 6 rfl) (mul_le_mul_of_nonneg_right (hbucket s14 6) (pow_nonneg hnx_nn 8))
  have hEaPB : |Ea * PB| ≤ (mulCeilS t.R (polyAbsBound u) : ℝ) / S_REAL * nx ^ 8 := by
    rw [abs_mul]
    calc |Ea| * |PB|
        ≤ ((t.R : ℝ) / S_REAL * nx ^ 8) * ((polyAbsBound u : ℝ) / S_REAL) :=
          mul_le_mul hEa_bd hPB_bd (abs_nonneg _)
            (mul_nonneg (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le) (pow_nonneg hnx_nn 8))
      _ = (((t.R : ℝ) / S_REAL) * ((polyAbsBound u : ℝ) / S_REAL)) * nx ^ 8 := by ring
      _ ≤ ((mulCeilS t.R (polyAbsBound u) : ℝ) / S_REAL) * nx ^ 8 :=
          mul_le_mul_of_nonneg_right (mulCeilS_spec _ _) (pow_nonneg hnx_nn 8)
  have hPAEb : |PA * Eb| ≤ (mulCeilS (polyAbsBound t) u.R : ℝ) / S_REAL * nx ^ 8 := by
    rw [abs_mul]
    calc |PA| * |Eb|
        ≤ ((polyAbsBound t : ℝ) / S_REAL) * ((u.R : ℝ) / S_REAL * nx ^ 8) :=
          mul_le_mul hPA_bd hEb_bd (abs_nonneg _)
            (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le)
      _ = (((polyAbsBound t : ℝ) / S_REAL) * ((u.R : ℝ) / S_REAL)) * nx ^ 8 := by ring
      _ ≤ ((mulCeilS (polyAbsBound t) u.R : ℝ) / S_REAL) * nx ^ 8 :=
          mul_le_mul_of_nonneg_right (mulCeilS_spec _ _) (pow_nonneg hnx_nn 8)
  have hEaEb : |Ea * Eb| ≤ (mulCeilS (mulCeilS t.R u.R) (rPowS t.r 8) : ℝ) / S_REAL * nx ^ 8 := by
    rw [abs_mul]
    have hr8 : nx ^ 8 ≤ (rPowS t.r 8 : ℝ) / S_REAL :=
      le_trans (pow_le_pow_left₀ hnx_nn hnx 8) (rPowS_spec hr0 hr 8)
    calc |Ea| * |Eb|
        ≤ ((t.R : ℝ) / S_REAL * nx ^ 8) * ((u.R : ℝ) / S_REAL * nx ^ 8) :=
          mul_le_mul hEa_bd hEb_bd (abs_nonneg _)
            (mul_nonneg (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le) (pow_nonneg hnx_nn 8))
      _ = (((t.R : ℝ) / S_REAL) * ((u.R : ℝ) / S_REAL)) * nx ^ 8 * nx ^ 8 := by ring
      _ ≤ (((mulCeilS t.R u.R : ℝ) / S_REAL) * ((rPowS t.r 8 : ℝ) / S_REAL)) * nx ^ 8 := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hnx_nn 8)
          exact mul_le_mul (mulCeilS_spec _ _) hr8 (pow_nonneg hnx_nn 8)
            (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le)
      _ ≤ ((mulCeilS (mulCeilS t.R u.R) (rPowS t.r 8) : ℝ) / S_REAL) * nx ^ 8 :=
          mul_le_mul_of_nonneg_right (mulCeilS_spec _ _) (pow_nonneg hnx_nn 8)
  rw [hdiff]
  have htri : |(T8 + T9 + T10 + T11 + T12 + T13 + T14) + (Ea * PB + PA * Eb + Ea * Eb)| ≤
      |T8| + |T9| + |T10| + |T11| + |T12| + |T13| + |T14| + |Ea * PB| + |PA * Eb| + |Ea * Eb| := by
    linarith [abs_add_le (T8 + T9 + T10 + T11 + T12 + T13 + T14) (Ea * PB + PA * Eb + Ea * Eb),
      abs_add_le (T8 + T9 + T10 + T11 + T12 + T13) T14,
      abs_add_le (T8 + T9 + T10 + T11 + T12) T13,
      abs_add_le (T8 + T9 + T10 + T11) T12,
      abs_add_le (T8 + T9 + T10) T11,
      abs_add_le (T8 + T9) T10,
      abs_add_le T8 T9,
      abs_add_le (Ea * PB + PA * Eb) (Ea * Eb),
      abs_add_le (Ea * PB) (PA * Eb)]
  have hR_eq : (mulRem t u : ℝ) / S_REAL * nx ^ 8 =
      (shiftCeilS s8 : ℝ) / S_REAL * nx ^ 8 +
      (mulCeilS (shiftCeilS s9) (rPowS t.r 1) : ℝ) / S_REAL * nx ^ 8 +
      (mulCeilS (shiftCeilS s10) (rPowS t.r 2) : ℝ) / S_REAL * nx ^ 8 +
      (mulCeilS (shiftCeilS s11) (rPowS t.r 3) : ℝ) / S_REAL * nx ^ 8 +
      (mulCeilS (shiftCeilS s12) (rPowS t.r 4) : ℝ) / S_REAL * nx ^ 8 +
      (mulCeilS (shiftCeilS s13) (rPowS t.r 5) : ℝ) / S_REAL * nx ^ 8 +
      (mulCeilS (shiftCeilS s14) (rPowS t.r 6) : ℝ) / S_REAL * nx ^ 8 +
      (mulCeilS t.R (polyAbsBound u) : ℝ) / S_REAL * nx ^ 8 +
      (mulCeilS (polyAbsBound t) u.R : ℝ) / S_REAL * nx ^ 8 +
      (mulCeilS (mulCeilS t.R u.R) (rPowS t.r 8) : ℝ) / S_REAL * nx ^ 8 := by
    simp only [mulRem, nat_add_eq, nat_mul_eq]
    dsimp only [s8, s9, s10, s11, s12, s13, s14,
      lt1, lt2, lt3, lt4, lt5, lt6, lt7, lu1, lu2, lu3, lu4, lu5, lu6, lu7]
    push_cast; ring
  rw [hR_eq]; linarith

private lemma convCoeff_poly_eq_aux (n : Nat) (a b : Fin 8 → Nat → ℝ) (m : Nat → Nat → ℝ) (d : Fin 8)
    (hpair : ∀ p1 p2 : Fin 8, p1.val + p2.val = d.val →
      (∑ s ∈ Finset.range n, (∑ i ∈ Finset.range (s + 1), a p1 i * b p2 (s - i)) * m d.val s) =
      (∑ s ∈ Finset.range n, a p1 s * m p1.val s) * (∑ s ∈ Finset.range n, b p2 s * m p2.val s)) :
    (∑ s ∈ Finset.range n, convCoeff a b d s * m d.val s) =
    ((degPairs d).map fun p =>
      (∑ s ∈ Finset.range n, a p.1 s * m p.1.val s) *
      (∑ s ∈ Finset.range n, b p.2 s * m p.2.val s)).sum := by
  have hlist : ∀ ps : List (Fin 8 × Fin 8), (∀ p ∈ ps, p.1.val + p.2.val = d.val) →
      (∑ s ∈ Finset.range n,
        ((ps.map fun p => ∑ i ∈ Finset.range (s + 1), a p.1 i * b p.2 (s - i)).sum) * m d.val s) =
      (ps.map fun p =>
        (∑ s ∈ Finset.range n, a p.1 s * m p.1.val s) *
        (∑ s ∈ Finset.range n, b p.2 s * m p.2.val s)).sum := by
    intro ps hps
    induction ps with
    | nil => simp only [List.map_nil, List.sum_nil, zero_mul, Finset.sum_const_zero]
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
      rw [hpair p.1 p.2 (hps p (List.mem_cons_self ..)), ih (fun q hq => hps q (List.mem_cons_of_mem p hq))]
  unfold convCoeff
  exact hlist (degPairs d) (degPairs_sum_eq d)

private lemma convCoeff_poly_eq {a b : Fin 8 → Nat → ℝ}
    (ha_supp : ∀ (d : Fin 8) (s : Nat), ¬ validSlot d.val s → a d s = 0)
    (hb_supp : ∀ (d : Fin 8) (s : Nat), ¬ validSlot d.val s → b d s = 0)
    (d : Fin 8) (x : Fin 5 → ℝ) :
    (∑ s ∈ Finset.range N_SLOTS, convCoeff a b d s * monom d.val s x) =
    ((degPairs d).map fun p =>
      (∑ s ∈ Finset.range N_SLOTS, a p.1 s * monom p.1.val s x) *
      (∑ s ∈ Finset.range N_SLOTS, b p.2 s * monom p.2.val s x)).sum :=
  convCoeff_poly_eq_aux N_SLOTS a b (fun k s => monom k s x) d fun p1 p2 hpd => by
    have h := convPair_poly_eq (d1 := p1) (d2 := p2) (by omega) (ha_supp p1) (hb_supp p2) x
    rwa [hpd] at h

/-- Soundness of SWAR Kronecker multiplication `mul t u`. -/
lemma mul_sound {t u : HTaylor5} {r_real : ℝ} {f g : (Fin 5 → ℝ) → ℝ}
    (ht : Sound t r_real f) (hu : Sound u r_real g)
    (hok : (mul t u).ok = true) :
    Sound (mul t u) r_real (fun x => f x * g x) := by
  rcases ht with ⟨a, hsa⟩
  rcases hu with ⟨b, hsb⟩
  have hm_all : (mul t u).m.allLe M_LIMIT = true := mul_ok_m hok
  have hdeg : ∀ d : Fin 8,
      (mul t u).poly.pos d < 2 ^ (N_SLOTS * W) ∧
      (mul t u).poly.neg d < 2 ^ (N_SLOTS * W) ∧
      (∀ s, slot ((mul t u).poly.pos d) s ≠ 0 → validSlot d.val s) ∧
      (∀ s, slot ((mul t u).poly.neg d) s ≠ 0 → validSlot d.val s) ∧
      (∑ s ∈ Finset.range N_SLOTS,
        (slot ((mul t u).poly.pos d) s + slot ((mul t u).poly.neg d) s)) = (mul t u).m.get d ∧
      (∀ s, |((degPairs d).map fun p => ∑ i ∈ Finset.range (s + 1),
          signedSlot t p.1 i * signedSlot u p.2 (s - i)).sum - signedSlot (mul t u) d s|
        ≤ 1 / S_REAL) := by
    intro d
    obtain ⟨hp, hn, hm⟩ := mul_deg_eq t u d
    have hraw := rawDegSpec_mulDegRaw hsa.valid hsb.valid d
    have hL : (d.val + 1) * (M_LIMIT * M_LIMIT) < 2 ^ W1 :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : d.val + 1 ≤ 8)) eight_mul_mLimit_sq_lt_half
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ :=
      normShiftDeg_spec hraw.p_lt hraw.n_lt hraw.p_supp hraw.n_supp hraw.l1_le hL
    refine ⟨hp ▸ n1, hn ▸ n2, hp ▸ n3, hn ▸ n4, ?_, ?_⟩
    · rw [hp, hn, hm]; exact n5
    · intro s
      have hdiv : ((slot (mulDegRaw t.poly u.poly d).1 s : ℝ) -
            (slot (mulDegRaw t.poly u.poly d).2 s : ℝ)) / (S_REAL * S_REAL) =
          ((degPairs d).map fun p => ∑ i ∈ Finset.range (s + 1),
            signedSlot t p.1 i * signedSlot u p.2 (s - i)).sum := by
        rw [hraw.real_eq s, list_sum_div, List.map_map]
        apply congrArg List.sum
        refine List.map_congr_left fun p _ => ?_
        dsimp only [Function.comp_apply]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [signedSlot]; ring
      have hns := n6 s
      rw [hdiv] at hns
      simpa only [signedSlot, hp, hn] using hns
  refine ⟨convCoeff a b, ?_⟩
  refine ⟨hok, hsa.r_nonneg, by rw [mul_r]; exact hsa.r_bound, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun d => (hdeg d).1, fun d => (hdeg d).2.1,
            fun d => (hdeg d).2.2.1, fun d => (hdeg d).2.2.2.1,
            fun d => le_of_eq (hdeg d).2.2.2.2.1,
            Deg8.allLe_iff.mp hm_all⟩
  · intro d s hnv
    unfold convCoeff
    refine List.sum_eq_zero fun v hv => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    have hdp := degPairs_sum_eq d p hp
    refine Finset.sum_eq_zero fun i hi => ?_
    by_cases h1 : validSlot p.1.val i
    · by_cases h2 : validSlot p.2.val (s - i)
      · exfalso
        have hi_le : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hv' := (validSlot_add (by omega : p.1.val + p.2.val ≤ 7) h1 h2).1
        rw [hdp, Nat.add_sub_of_le hi_le] at hv'
        exact hnv hv'
      · rw [hsb.a_supp p.2 (s - i) h2, mul_zero]
    · rw [hsa.a_supp p.1 i h1, zero_mul]
  · intro d s hv
    have hzero_const : ∀ {z : HTaylor5} {g : (Fin 5 → ℝ) → ℝ} {c : Fin 8 → Nat → ℝ},
        SoundWith z r_real g c → z.m.d0 = 0 → z.rad.d0 = 0 →
        z.poly.p0 = 0 ∧ z.poly.n0 = 0 ∧ c 0 0 = 0 := by
      intro z g c hz hm0 hr0
      have hl1 := hz.valid.l1_le 0
      have hm0' : z.m.get 0 = 0 := hm0
      rw [hm0'] at hl1
      have hslot0 : ∀ k < N_SLOTS, slot z.poly.p0 k = 0 ∧ slot z.poly.n0 k = 0 := by
        intro k hk
        have hle := le_trans (Finset.single_le_sum
          (f := fun j => slot (z.poly.pos 0) j + slot (z.poly.neg 0) j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)) hl1
        have hp0 : slot z.poly.p0 k = 0 := by change slot (z.poly.pos 0) k = 0; omega
        have hn0 : slot z.poly.n0 k = 0 := by change slot (z.poly.neg 0) k = 0; omega
        exact ⟨hp0, hn0⟩
      have hp0_eq : z.poly.p0 = 0 := by
        rw [← sum_slot_eq N_SLOTS z.poly.p0 (hz.valid.pos_lt 0)]
        refine Finset.sum_eq_zero fun k hk => by rw [(hslot0 k (Finset.mem_range.mp hk)).1, zero_mul]
      have hn0_eq : z.poly.n0 = 0 := by
        rw [← sum_slot_eq N_SLOTS z.poly.n0 (hz.valid.neg_lt 0)]
        refine Finset.sum_eq_zero fun k hk => by rw [(hslot0 k (Finset.mem_range.mp hk)).2, zero_mul]
      have hc0 : c 0 0 = 0 := by
        have hcb := hz.coeff_bound 0 0 (⟨by decide, by decide⟩ : validSlot 0 0)
        have hrad0 : z.rad.get 0 = 0 := hr0
        have hsg : signedSlot z 0 0 = 0 := by
          simp only [signedSlot, HPoly5.pos, HPoly5.neg, hp0_eq, hn0_eq, slot_zero, Nat.cast_zero, sub_self, zero_div]
        rw [hsg, hrad0, sub_zero, Nat.cast_zero, zero_div] at hcb
        exact abs_nonpos_iff.mp hcb
      exact ⟨hp0_eq, hn0_eq, hc0⟩
    by_cases hcase0 : d = 0 ∧
        ((Nat.beq t.m.d0 0 && Nat.beq t.rad.d0 0) || (Nat.beq u.m.d0 0 && Nat.beq u.rad.d0 0)) = true
    · obtain ⟨rfl, hd0z⟩ := hcase0
      have hs0 : s = 0 := by
        have hr := slot_reconstruct hv.1
        have hsum : e0Of s + e1Of s + e2Of s + e3Of s ≤ 0 := hv.2
        simp only [slotIdx, nat_add_eq, nat_mul_eq] at hr; omega
      subst hs0
      have hd0z' : (t.m.d0 = 0 ∧ t.rad.d0 = 0) ∨ (u.m.d0 = 0 ∧ u.rad.d0 = 0) := by
        simpa only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] using hd0z
      have hmul0 : mulDeg0 t.poly u.poly = (0, 0) ∧ convCoeff a b 0 0 = 0 := by
        rcases hd0z' with ⟨hm0, hr0⟩ | ⟨hm0, hr0⟩
        · obtain ⟨hp0, hn0, ha0⟩ := hzero_const hsa hm0 hr0
          refine ⟨by simp [mulDeg0, mulPair, hp0, hn0], ?_⟩
          simp [convCoeff, degPairs, ha0]
        · obtain ⟨hp0, hn0, hb0⟩ := hzero_const hsb hm0 hr0
          refine ⟨by simp [mulDeg0, mulPair, hp0, hn0], ?_⟩
          simp [convCoeff, degPairs, hb0]
      have hcas0 := cancelAndShift_spec (p := 0) (n := 0)
        (Nat.two_pow_pos _) (Nat.two_pow_pos _)
        (fun _ _ => by rw [slot_zero]; exact Nat.two_pow_pos _)
        (fun _ _ => by rw [slot_zero]; exact Nat.two_pow_pos _)
      have hsg0 : signedSlot (mul t u) 0 0 = 0 := by
        obtain ⟨hp, hn, _⟩ := mul_deg_eq t u 0
        have hp_eq : (mul t u).poly.pos 0 = (cancelAndShift 0 0).1 := by
          rw [hp]; change (normShiftDeg (mulDeg0 t.poly u.poly)).1.1 = _
          rw [hmul0.1]; rfl
        have hn_eq : (mul t u).poly.neg 0 = (cancelAndShift 0 0).2 := by
          rw [hn]; change (normShiftDeg (mulDeg0 t.poly u.poly)).1.2 = _
          rw [hmul0.1]; rfl
        simp only [signedSlot, hp_eq, hn_eq, hcas0.2.2.1 0, hcas0.2.2.2 0, slot_zero, Nat.sub_self,
          Nat.zero_div, Nat.cast_zero, sub_self, zero_div]
      rw [hmul0.2, hsg0, sub_zero, abs_zero]
      exact div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le
    · have herr1 := sumPairRad_err hsa hsb hv.1 (degPairs d)
      have herr2 := (hdeg d).2.2.2.2.2 s
      have hrad_nat : (mulRad t u).get d = 1 + sumPairRad t u (degPairs d) := by
        by_cases hd0 : d = 0
        · subst hd0
          have hfalse : ((Nat.beq t.m.d0 0 && Nat.beq t.rad.d0 0) ||
              (Nat.beq u.m.d0 0 && Nat.beq u.rad.d0 0)) = false := by
            cases h : ((Nat.beq t.m.d0 0 && Nat.beq t.rad.d0 0) ||
                (Nat.beq u.m.d0 0 && Nat.beq u.rad.d0 0))
            · rfl
            · exact absurd ⟨rfl, h⟩ hcase0
          rw [mulRad_get_zero, hfalse]; rfl
        · exact mulRad_get_pos t u hd0
      have hrad : ((mul t u).rad.get d : ℝ) / S_REAL =
          1 / S_REAL + (sumPairRad t u (degPairs d) : ℝ) / S_REAL := by
        rw [mul_rad, hrad_nat, Nat.cast_add, Nat.cast_one, add_div]
      rw [hrad]
      unfold convCoeff
      have htri : |((degPairs d).map fun p => ∑ i ∈ Finset.range (s + 1), a p.1 i * b p.2 (s - i)).sum -
            signedSlot (mul t u) d s| ≤
          |((degPairs d).map fun p => ∑ i ∈ Finset.range (s + 1), a p.1 i * b p.2 (s - i)).sum -
            ((degPairs d).map fun p => ∑ i ∈ Finset.range (s + 1), signedSlot t p.1 i * signedSlot u p.2 (s - i)).sum| +
          |((degPairs d).map fun p => ∑ i ∈ Finset.range (s + 1), signedSlot t p.1 i * signedSlot u p.2 (s - i)).sum -
            signedSlot (mul t u) d s| := abs_sub_le _ _ _
      linarith only [htri, herr1, herr2]
  · intro x hx
    simp_rw [convCoeff_poly_eq hsa.a_supp hsb.a_supp _ x]
    rw [mul_R]
    exact mul_rem_bound_aux
      (Pa := fun d => ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x)
      (Pb := fun d => ∑ s ∈ Finset.range N_SLOTS, b d s * monom d.val s x)
      hsa.r_nonneg hsa.r_bound (normInf_nonneg x) (normInf_le_iff.mpr hx)
      (fun d => hsa.abs_deg_le d x) (fun d => hsb.abs_deg_le d x)
      (hsa.abs_poly_le hx) (hsb.abs_poly_le hx) (hsa.rem_bound x hx) (hsb.rem_bound x hx)

/-- Fixed-point scalar multiplication `(cPos - cNeg)/2^64 ± cRad/2^64` times `t`. -/
@[inline] def scale (cPos cNeg cRad : Nat) (t : HTaylor5) : HTaylor5 :=
  mul (const cPos cNeg cRad t.r) t

lemma scale_sound {cPos cNeg cRad : Nat} {t : HTaylor5} {r_real c : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    (hc : |c - ((cPos : ℝ) - (cNeg : ℝ)) / S_REAL| ≤ (cRad : ℝ) / S_REAL)
    (ht : Sound t r_real f) (hok : (scale cPos cNeg cRad t).ok = true) :
    Sound (scale cPos cNeg cRad t) r_real (fun x => c * f x) := by
  rcases ht with ⟨a, hsa⟩
  exact mul_sound (const_sound hsa.r_nonneg hsa.r_bound hc (mul_ok_left hok)) ⟨a, hsa⟩ hok

/-- Exact rational scalar multiplication `(p / q) * t` (`q > 0`). -/
@[inline] def scaleRat (p : Int) (q : Nat) (t : HTaylor5) : HTaylor5 :=
  mul (constRat p q t.r) t

lemma scaleRat_sound (p : Int) {q : Nat} {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    (hq : 0 < q) (ht : Sound t r_real f) (hok : (scaleRat p q t).ok = true) :
    Sound (scaleRat p q t) r_real (fun x => ((p : ℝ) / (q : ℝ)) * f x) := by
  rcases ht with ⟨a, hsa⟩
  exact mul_sound (constRat_sound p hq hsa.r_nonneg hsa.r_bound (mul_ok_left hok)) ⟨a, hsa⟩ hok

/-- Squaring `t^2` in `HTaylor5`. -/
@[inline] def sq (t : HTaylor5) : HTaylor5 := mul t t

lemma sq_sound {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    (ht : Sound t r_real f) (hok : (sq t).ok = true) :
    Sound (sq t) r_real (fun x => (f x) ^ 2) := by
  have h := mul_sound ht ht hok
  have hfun : (fun x => f x * f x) = (fun x => (f x) ^ 2) := by ext x; ring
  rwa [hfun] at h

/-- Cubing `t^3` in `HTaylor5`. -/
@[inline] def cube (t : HTaylor5) : HTaylor5 := mul (sq t) t

lemma cube_sound {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    (ht : Sound t r_real f) (hok : (cube t).ok = true) :
    Sound (cube t) r_real (fun x => (f x) ^ 3) := by
  have h := mul_sound (sq_sound ht (mul_ok_left hok)) ht hok
  have hfun : (fun x => (f x) ^ 2 * f x) = (fun x => (f x) ^ 3) := by ext x; ring
  rwa [hfun] at h

/-- Lipschitz bound `L_lip` (scale `2^64`) such that `|y(x)| ≤ (L_lip / 2^64) * ‖x‖_∞` when `y(0) = 0`. -/
def lipBound (ty : HTaylor5) : Nat :=
  Nat.add (degL1Upper ty 1)
    (Nat.add (mulCeilS (degL1Upper ty 2) (rPowS ty.r 1))
      (Nat.add (mulCeilS (degL1Upper ty 3) (rPowS ty.r 2))
        (Nat.add (mulCeilS (degL1Upper ty 4) (rPowS ty.r 3))
          (Nat.add (mulCeilS (degL1Upper ty 5) (rPowS ty.r 4))
            (Nat.add (mulCeilS (degL1Upper ty 6) (rPowS ty.r 5))
              (Nat.add (mulCeilS (degL1Upper ty 7) (rPowS ty.r 6))
                (mulCeilS ty.R (rPowS ty.r 7))))))))

/-- Polynomial part `(1 - y)(1 + y^2)(1 + y^4)` of `invOneAdd`. -/
def invOneAddPoly (ty : HTaylor5) : HTaylor5 :=
  let one := const SCALE 0 0 ty.r
  let y2 := sq ty
  let y4 := sq y2
  mul (mul (sub one ty) (add one y2)) (add one y4)

private lemma invOneAddPoly_sound {ty : HTaylor5} {r_real : ℝ} {y : (Fin 5 → ℝ) → ℝ}
    (hy : Sound ty r_real y) (hok : (invOneAddPoly ty).ok = true) :
    Sound (invOneAddPoly ty) r_real (fun x => ((1 - y x) * (1 + (y x) ^ 2)) * (1 + ((y x) ^ 2) ^ 2)) := by
  rcases hy with ⟨ay, hsy⟩
  unfold invOneAddPoly at hok ⊢
  set one := const SCALE 0 0 ty.r
  set y2 := sq ty
  set y4 := sq y2
  have hmul1_ok : (mul (sub one ty) (add one y2)).ok = true := mul_ok_left hok
  have hadd4_ok : (add one y4).ok = true := mul_ok_right hok
  have hsub1_ok : (sub one ty).ok = true := mul_ok_left hmul1_ok
  have hadd2_ok : (add one y2).ok = true := mul_ok_right hmul1_ok
  have hy2_ok : y2.ok = true := add_ok_right hadd2_ok
  have hy4_ok : y4.ok = true := add_ok_right hadd4_ok
  have hone_ok : one.ok = true := by
    simp only [one, const, nat_add_eq, add_zero, Nat.ble_eq]; exact scale_le_mLimit
  have hs_one : Sound one r_real (fun _ => (1 : ℝ)) :=
    const_sound hsy.r_nonneg hsy.r_bound
      (by simp [cast_SCALE, div_self (ne_of_gt S_REAL_pos)]) hone_ok
  have hs_y2 : Sound y2 r_real (fun x => (y x) ^ 2) := sq_sound ⟨ay, hsy⟩ hy2_ok
  have hs_y4 : Sound y4 r_real (fun x => ((y x) ^ 2) ^ 2) := sq_sound hs_y2 hy4_ok
  exact mul_sound (mul_sound (sub_sound hs_one ⟨ay, hsy⟩ hsub1_ok) (add_sound hs_one hs_y2 hadd2_ok) hmul1_ok)
    (add_sound hs_one hs_y4 hadd4_ok) hok

/-- Geometric remainder bound `⌈L_lip^8 / (1 - ρ)⌉` (in scale `2^64`) for `invOneAdd`. -/
def invOneAddRGeom (lip rho : Nat) : Nat :=
  let l2 := mulCeilS lip lip
  let l4 := mulCeilS l2 l2
  let l8 := mulCeilS l4 l4
  divCeil (Nat.mul l8 SCALE) (Nat.sub SCALE rho)

private lemma invOneAddRGeom_spec {lip rho : Nat} {yx nx : ℝ}
    (hrho : rho < SCALE) (hnx_nn : 0 ≤ nx)
    (hy_lip : |yx| ≤ (lip : ℝ) / S_REAL * nx)
    (hy_rho : |yx| ≤ (rho : ℝ) / S_REAL) :
    0 < 1 + yx ∧
    |yx ^ 8 / (1 + yx)| ≤ (invOneAddRGeom lip rho : ℝ) / S_REAL * nx ^ 8 := by
  set l2 := mulCeilS lip lip
  set l4 := mulCeilS l2 l2
  set l8 := mulCeilS l4 l4
  have hdenom_pos_nat : 0 < SCALE - rho := Nat.sub_pos_of_lt hrho
  have hdenom_ge : ((SCALE - rho : Nat) : ℝ) / S_REAL ≤ 1 + yx := by
    have h1 : (rho : ℝ) / S_REAL + ((SCALE - rho : Nat) : ℝ) / S_REAL = 1 := by
      rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le (le_of_lt hrho), cast_SCALE,
          div_self (ne_of_gt S_REAL_pos)]
    have h2 := neg_le_of_abs_le hy_rho
    linarith
  have hdenom_pos : 0 < 1 + yx := lt_of_lt_of_le
    (div_pos (Nat.cast_pos.mpr hdenom_pos_nat) S_REAL_pos) hdenom_ge
  refine ⟨hdenom_pos, ?_⟩
  have hl8_bound : ((lip : ℝ) / S_REAL) ^ 8 ≤ (l8 : ℝ) / S_REAL := by
    have h2 : ((lip : ℝ) / S_REAL) ^ 2 ≤ (l2 : ℝ) / S_REAL := by
      rw [pow_two]; exact mulCeilS_spec lip lip
    have h4 : ((lip : ℝ) / S_REAL) ^ 4 ≤ (l4 : ℝ) / S_REAL := by
      have hnn : 0 ≤ ((lip : ℝ) / S_REAL) ^ 2 := sq_nonneg _
      calc ((lip : ℝ) / S_REAL) ^ 4 = ((lip : ℝ) / S_REAL) ^ 2 * ((lip : ℝ) / S_REAL) ^ 2 := by ring
        _ ≤ ((l2 : ℝ) / S_REAL) * ((l2 : ℝ) / S_REAL) :=
            mul_le_mul h2 h2 hnn (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le)
        _ ≤ (l4 : ℝ) / S_REAL := mulCeilS_spec l2 l2
    have hnn4 : 0 ≤ ((lip : ℝ) / S_REAL) ^ 4 := by positivity
    calc ((lip : ℝ) / S_REAL) ^ 8 = ((lip : ℝ) / S_REAL) ^ 4 * ((lip : ℝ) / S_REAL) ^ 4 := by ring
      _ ≤ ((l4 : ℝ) / S_REAL) * ((l4 : ℝ) / S_REAL) :=
          mul_le_mul h4 h4 hnn4 (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le)
      _ ≤ (l8 : ℝ) / S_REAL := mulCeilS_spec l4 l4
  rw [abs_div, abs_pow, abs_of_pos hdenom_pos]
  have hnum : |yx| ^ 8 ≤ (l8 : ℝ) / S_REAL * nx ^ 8 := calc
    |yx| ^ 8 ≤ ((lip : ℝ) / S_REAL * nx) ^ 8 := pow_le_pow_left₀ (abs_nonneg _) hy_lip 8
    _ = ((lip : ℝ) / S_REAL) ^ 8 * nx ^ 8 := mul_pow _ _ 8
    _ ≤ (l8 : ℝ) / S_REAL * nx ^ 8 := mul_le_mul_of_nonneg_right hl8_bound (pow_nonneg hnx_nn 8)
  have hden_posR : (0 : ℝ) < ((SCALE - rho : Nat) : ℝ) / S_REAL :=
    div_pos (Nat.cast_pos.mpr hdenom_pos_nat) S_REAL_pos
  have hdiv_le : (l8 : ℝ) / S_REAL / (((SCALE - rho : Nat) : ℝ) / S_REAL) ≤
      (invOneAddRGeom lip rho : ℝ) / S_REAL := by
    have hsimp : (l8 : ℝ) / S_REAL / (((SCALE - rho : Nat) : ℝ) / S_REAL) =
        (((Nat.mul l8 SCALE : Nat) : ℝ) / ((Nat.sub SCALE rho : Nat) : ℝ)) / S_REAL := by
      simp only [nat_mul_eq, nat_sub_eq, Nat.cast_mul, cast_SCALE]
      field_simp [ne_of_gt S_REAL_pos, ne_of_gt (Nat.cast_pos.mpr hdenom_pos_nat)]
    rw [hsimp]
    exact div_le_div_of_nonneg_right (divCeil_spec hdenom_pos_nat) S_REAL_pos.le
  calc |yx| ^ 8 / (1 + yx)
      ≤ ((l8 : ℝ) / S_REAL * nx ^ 8) / (1 + yx) :=
        div_le_div_of_nonneg_right hnum hdenom_pos.le
    _ ≤ ((l8 : ℝ) / S_REAL * nx ^ 8) / (((SCALE - rho : Nat) : ℝ) / S_REAL) :=
        div_le_div_of_nonneg_left
          (mul_nonneg (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le) (pow_nonneg hnx_nn 8))
          hden_posR hdenom_ge
    _ = ((l8 : ℝ) / S_REAL / (((SCALE - rho : Nat) : ℝ) / S_REAL)) * nx ^ 8 := by ring
    _ ≤ (invOneAddRGeom lip rho : ℝ) / S_REAL * nx ^ 8 :=
        mul_le_mul_of_nonneg_right hdiv_le (pow_nonneg hnx_nn 8)

/-- Zero-calculus rational inversion `1 / (1 + y)` using `(1 - y)(1 + y^2)(1 + y^4) + y^8 / (1 + y)`. -/
def invOneAdd (ty : HTaylor5) : HTaylor5 :=
  let zero0 := Nat.beq ty.poly.p0 0 && Nat.beq ty.poly.n0 0 && Nat.beq ty.rad.d0 0
  let lip := lipBound ty
  let rho := mulCeilS lip ty.r
  let okDomain := ty.ok && zero0 && Nat.blt rho SCALE
  if okDomain then
    let pInv := invOneAddPoly ty
    { pInv with R := Nat.add pInv.R (invOneAddRGeom lip rho) }
  else
    { ty with ok := false }

private lemma invOneAdd_ok_cond {ty : HTaylor5} (hok : (invOneAdd ty).ok = true) :
    (ty.ok && (Nat.beq ty.poly.p0 0 && Nat.beq ty.poly.n0 0 && Nat.beq ty.rad.d0 0) &&
      Nat.blt (mulCeilS (lipBound ty) ty.r) SCALE) = true := by
  unfold invOneAdd at hok
  dsimp only at hok
  split_ifs at hok with hdom
  exact hdom

private lemma invOneAdd_eq_pos {ty : HTaylor5}
    (hdom : (ty.ok && (Nat.beq ty.poly.p0 0 && Nat.beq ty.poly.n0 0 && Nat.beq ty.rad.d0 0) &&
      Nat.blt (mulCeilS (lipBound ty) ty.r) SCALE) = true) :
    invOneAdd ty =
      { invOneAddPoly ty with
        R := Nat.add (invOneAddPoly ty).R (invOneAddRGeom (lipBound ty) (mulCeilS (lipBound ty) ty.r)) } := by
  unfold invOneAdd
  dsimp only
  simp only [hdom, ↓reduceIte]

/-- Abstract remainder-widening combinator: adding `dR` to `t.R` preserves `SoundWith`
    without ever unfolding `t`! -/
private lemma soundWith_add_R {t : HTaylor5} {r_real : ℝ} {f g : (Fin 5 → ℝ) → ℝ}
    {a : Fin 8 → Nat → ℝ} {dR : Nat}
    (hs : SoundWith t r_real f a)
    (hdiff : ∀ x : Fin 5 → ℝ, (∀ i, |x i| ≤ r_real) →
      |g x - f x| ≤ (dR : ℝ) / S_REAL * (normInf x) ^ 8) :
    SoundWith { t with R := Nat.add t.R dR } r_real g a := by
  refine ⟨hs.ok_true, hs.r_nonneg, hs.r_bound, hs.valid, hs.a_supp, hs.coeff_bound, fun x hx => ?_⟩
  have hsplit : g x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x =
      (g x - f x) + (f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) := by ring
  rw [hsplit]
  have hR : ((Nat.add t.R dR : Nat) : ℝ) / S_REAL * (normInf x) ^ 8 =
      (dR : ℝ) / S_REAL * (normInf x) ^ 8 + (t.R : ℝ) / S_REAL * (normInf x) ^ 8 := by
    rw [nat_add_eq, Nat.cast_add]; ring
  change |g x - f x + (f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x)| ≤
      ((Nat.add t.R dR : Nat) : ℝ) / S_REAL * (normInf x) ^ 8
  rw [hR]
  exact le_trans (abs_add_le _ _) (add_le_add (hdiff x hx) (hs.rem_bound x hx))

private lemma lipBound_aux {ty : HTaylor5} {r_real nx yx : ℝ} {Py : Fin 8 → ℝ}
    (hr0 : 0 ≤ r_real) (hr : r_real ≤ (ty.r : ℝ) / S_REAL)
    (hnx_nn : 0 ≤ nx) (hnx : nx ≤ r_real)
    (h0 : Py 0 = 0)
    (hdeg : ∀ d : Fin 8, |Py d| ≤ (degL1Upper ty d : ℝ) / S_REAL * nx ^ d.val)
    (hrem0 : |yx - ∑ d : Fin 8, Py d| ≤ (ty.R : ℝ) / S_REAL * nx ^ 8) :
    |yx| ≤ (lipBound ty : ℝ) / S_REAL * nx := by
  have hterm : ∀ (d : Fin 8), 1 ≤ d.val →
      |Py d| ≤ (mulCeilS (degL1Upper ty d) (rPowS ty.r (d.val - 1)) : ℝ) / S_REAL * nx := by
    intro d hd1
    have hpow : nx ^ d.val ≤ ((rPowS ty.r (d.val - 1) : ℝ) / S_REAL) * nx := by
      have hexp : d.val = (d.val - 1) + 1 := by omega
      conv_lhs => rw [hexp, pow_succ]
      exact mul_le_mul_of_nonneg_right
        (le_trans (pow_le_pow_left₀ hnx_nn hnx _) (rPowS_spec hr0 hr _)) hnx_nn
    calc |Py d|
        ≤ (degL1Upper ty d : ℝ) / S_REAL * nx ^ d.val := hdeg d
      _ ≤ (degL1Upper ty d : ℝ) / S_REAL * (((rPowS ty.r (d.val - 1) : ℝ) / S_REAL) * nx) :=
          mul_le_mul_of_nonneg_left hpow (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le)
      _ = ((degL1Upper ty d : ℝ) / S_REAL * ((rPowS ty.r (d.val - 1) : ℝ) / S_REAL)) * nx := by ring
      _ ≤ (mulCeilS (degL1Upper ty d) (rPowS ty.r (d.val - 1)) : ℝ) / S_REAL * nx :=
          mul_le_mul_of_nonneg_right (mulCeilS_spec _ _) hnx_nn
  have h1 : |Py 1| ≤ (degL1Upper ty 1 : ℝ) / S_REAL * nx := by simpa using hdeg 1
  have h2 : |Py 2| ≤ (mulCeilS (degL1Upper ty 2) (rPowS ty.r 1) : ℝ) / S_REAL * nx := hterm 2 (by decide)
  have h3 : |Py 3| ≤ (mulCeilS (degL1Upper ty 3) (rPowS ty.r 2) : ℝ) / S_REAL * nx := hterm 3 (by decide)
  have h4 : |Py 4| ≤ (mulCeilS (degL1Upper ty 4) (rPowS ty.r 3) : ℝ) / S_REAL * nx := hterm 4 (by decide)
  have h5 : |Py 5| ≤ (mulCeilS (degL1Upper ty 5) (rPowS ty.r 4) : ℝ) / S_REAL * nx := hterm 5 (by decide)
  have h6 : |Py 6| ≤ (mulCeilS (degL1Upper ty 6) (rPowS ty.r 5) : ℝ) / S_REAL * nx := hterm 6 (by decide)
  have h7 : |Py 7| ≤ (mulCeilS (degL1Upper ty 7) (rPowS ty.r 6) : ℝ) / S_REAL * nx := hterm 7 (by decide)
  have hrem : |yx - ∑ d : Fin 8, Py d| ≤ (mulCeilS ty.R (rPowS ty.r 7) : ℝ) / S_REAL * nx := by
    have hpow8 : nx ^ 8 ≤ ((rPowS ty.r 7 : ℝ) / S_REAL) * nx := by
      rw [show (8 : Nat) = 7 + 1 from rfl, pow_succ]
      exact mul_le_mul_of_nonneg_right
        (le_trans (pow_le_pow_left₀ hnx_nn hnx 7) (rPowS_spec hr0 hr 7)) hnx_nn
    calc |yx - ∑ d : Fin 8, Py d|
        ≤ (ty.R : ℝ) / S_REAL * nx ^ 8 := hrem0
      _ ≤ (ty.R : ℝ) / S_REAL * (((rPowS ty.r 7 : ℝ) / S_REAL) * nx) :=
          mul_le_mul_of_nonneg_left hpow8 (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le)
      _ = ((ty.R : ℝ) / S_REAL * ((rPowS ty.r 7 : ℝ) / S_REAL)) * nx := by ring
      _ ≤ (mulCeilS ty.R (rPowS ty.r 7) : ℝ) / S_REAL * nx :=
          mul_le_mul_of_nonneg_right (mulCeilS_spec _ _) hnx_nn
  set e0 := yx - ∑ d : Fin 8, Py d
  have hrem' : |e0| ≤ (mulCeilS ty.R (rPowS ty.r 7) : ℝ) / S_REAL * nx := hrem
  have hy_eq : yx = e0 + Py 1 + Py 2 + Py 3 + Py 4 + Py 5 + Py 6 + Py 7 := by
    have hsum8 : (∑ d : Fin 8, Py d) = Py 1 + Py 2 + Py 3 + Py 4 + Py 5 + Py 6 + Py 7 := by
      rw [Fin.sum_univ_eight, h0, zero_add]
    dsimp only [e0]; rw [hsum8]; ring
  have htri : |yx| ≤ |e0| + |Py 1| + |Py 2| + |Py 3| + |Py 4| + |Py 5| + |Py 6| + |Py 7| := by
    rw [hy_eq]
    linarith only [abs_add_le (e0 + Py 1 + Py 2 + Py 3 + Py 4 + Py 5 + Py 6) (Py 7),
      abs_add_le (e0 + Py 1 + Py 2 + Py 3 + Py 4 + Py 5) (Py 6),
      abs_add_le (e0 + Py 1 + Py 2 + Py 3 + Py 4) (Py 5),
      abs_add_le (e0 + Py 1 + Py 2 + Py 3) (Py 4),
      abs_add_le (e0 + Py 1 + Py 2) (Py 3),
      abs_add_le (e0 + Py 1) (Py 2),
      abs_add_le e0 (Py 1)]
  have hlip_eq : (lipBound ty : ℝ) / S_REAL * nx =
      (degL1Upper ty 1 : ℝ) / S_REAL * nx +
      ((mulCeilS (degL1Upper ty 2) (rPowS ty.r 1) : ℝ) / S_REAL * nx +
      ((mulCeilS (degL1Upper ty 3) (rPowS ty.r 2) : ℝ) / S_REAL * nx +
      ((mulCeilS (degL1Upper ty 4) (rPowS ty.r 3) : ℝ) / S_REAL * nx +
      ((mulCeilS (degL1Upper ty 5) (rPowS ty.r 4) : ℝ) / S_REAL * nx +
      ((mulCeilS (degL1Upper ty 6) (rPowS ty.r 5) : ℝ) / S_REAL * nx +
      ((mulCeilS (degL1Upper ty 7) (rPowS ty.r 6) : ℝ) / S_REAL * nx +
      (mulCeilS ty.R (rPowS ty.r 7) : ℝ) / S_REAL * nx)))))) := by
    simp only [lipBound, nat_add_eq, Nat.cast_add, add_div, add_mul]
  rw [hlip_eq]
  linarith only [htri, hrem', h1, h2, h3, h4, h5, h6, h7]

lemma invOneAdd_sound {ty : HTaylor5} {r_real : ℝ} {y : (Fin 5 → ℝ) → ℝ}
    (hy : Sound ty r_real y) (hok : (invOneAdd ty).ok = true) :
    Sound (invOneAdd ty) r_real (fun x => (1 + y x)⁻¹) := by
  rcases hy with ⟨ay, hsy⟩
  have hdom := invOneAdd_ok_cond hok
  have heq_inv := invOneAdd_eq_pos hdom
  rw [heq_inv] at hok ⊢
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hdom
  obtain ⟨⟨_, ⟨hp0, hn0⟩, hrad0⟩, hrho⟩ := hdom
  have hpInv_ok : (invOneAddPoly ty).ok = true := hok
  have hs_pInv := invOneAddPoly_sound ⟨ay, hsy⟩ hpInv_ok
  rcases hs_pInv with ⟨ap, hsp⟩
  have hdeg0 : ∀ x, (∑ s ∈ Finset.range N_SLOTS, ay 0 s * monom 0 s x) = 0 := by
    intro x
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs0 : s = 0
    · subst hs0
      have hv0 : validSlot 0 0 := ⟨by decide, by decide⟩
      have hc := hsy.coeff_bound 0 0 hv0
      have hsgn0 : signedSlot ty 0 0 = 0 := by
        simp [signedSlot, HPoly5.pos, HPoly5.neg, hp0, hn0, slot_zero]
      have hr0 : ty.rad.get 0 = 0 := hrad0
      rw [hsgn0, hr0, sub_zero, Nat.cast_zero, zero_div] at hc
      have ha0 : ay 0 0 = 0 := abs_nonpos_iff.mp hc
      rw [ha0, zero_mul]
    · have hnv : ¬ validSlot 0 s := by
        intro hv
        have hr := slot_reconstruct hv.1
        have hsum : e0Of s + e1Of s + e2Of s + e3Of s ≤ 0 := hv.2
        simp only [slotIdx, nat_add_eq, nat_mul_eq] at hr
        omega
      rw [hsy.a_supp 0 s hnv, zero_mul]
  refine ⟨ap, soundWith_add_R hsp fun x hx => ?_⟩
  have hnx : normInf x ≤ r_real := normInf_le_iff.mpr hx
  have hy_lip : |y x| ≤ (lipBound ty : ℝ) / S_REAL * normInf x :=
    lipBound_aux (Py := fun d => ∑ s ∈ Finset.range N_SLOTS, ay d s * monom d.val s x)
      hsy.r_nonneg hsy.r_bound (normInf_nonneg x) hnx
      (by rw [show (0 : Fin 8).val = 0 from rfl]; exact hdeg0 x)
      (fun d => hsy.abs_deg_le d x) (hsy.rem_bound x hx)
  have hy_rho : |y x| ≤ (mulCeilS (lipBound ty) ty.r : ℝ) / S_REAL := calc
    |y x| ≤ (lipBound ty : ℝ) / S_REAL * normInf x := hy_lip
    _ ≤ (lipBound ty : ℝ) / S_REAL * r_real := mul_le_mul_of_nonneg_left hnx (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le)
    _ ≤ (lipBound ty : ℝ) / S_REAL * ((ty.r : ℝ) / S_REAL) :=
        mul_le_mul_of_nonneg_left hsy.r_bound (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le)
    _ ≤ (mulCeilS (lipBound ty) ty.r : ℝ) / S_REAL := mulCeilS_spec _ _
  obtain ⟨hdenom_pos, hgeom⟩ := invOneAddRGeom_spec hrho (normInf_nonneg x) hy_lip hy_rho
  have halg : (1 + y x)⁻¹ - ((1 - y x) * (1 + (y x) ^ 2)) * (1 + ((y x) ^ 2) ^ 2) =
      (y x) ^ 8 / (1 + y x) := by
    have hne : 1 + y x ≠ 0 := ne_of_gt hdenom_pos
    field_simp [hne]; ring
  rw [halg]; exact hgeom

/-- Zero-calculus rational inversion `1 / (c0 + y)` for a positive integer `c0 > 0` (`y(0) = 0`). -/
def invNatAdd (c0 : Nat) (ty : HTaylor5) : HTaylor5 :=
  if Nat.beq c0 0 then { ty with ok := false }
  else if Nat.beq c0 1 then invOneAdd ty
  else scaleRat 1 c0 (invOneAdd (scaleRat 1 c0 ty))

lemma invNatAdd_sound {c0 : Nat} {ty : HTaylor5} {r_real : ℝ} {y : (Fin 5 → ℝ) → ℝ}
    (hc0 : 0 < c0) (hy : Sound ty r_real y) (hok : (invNatAdd c0 ty).ok = true) :
    Sound (invNatAdd c0 ty) r_real (fun x => ((c0 : ℝ) + y x)⁻¹) := by
  have hc0b : Nat.beq c0 0 = false := by cases c0 with | zero => omega | succ _ => rfl
  unfold invNatAdd at hok ⊢
  simp only [hc0b, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  by_cases hc1 : c0 = 1
  · subst hc1
    have h1 : Nat.beq 1 1 = true := rfl
    simp only [h1, ↓reduceIte, Nat.cast_one] at hok ⊢
    exact invOneAdd_sound hy hok
  · have hc1b : Nat.beq c0 1 = false := by
      cases c0 with | zero => omega | succ n => cases n with | zero => contradiction | succ _ => rfl
    simp only [hc1b, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have hinv_ok : (invOneAdd (scaleRat 1 c0 ty)).ok = true := mul_ok_right hok
    have hsc_ok : (scaleRat 1 c0 ty).ok = true := by
      have hdom := invOneAdd_ok_cond hinv_ok
      simp only [Bool.and_eq_true] at hdom; exact hdom.1.1
    have h1 := scaleRat_sound 1 hc0 hy hsc_ok
    have h2 := invOneAdd_sound h1 hinv_ok
    have h3 := scaleRat_sound 1 hc0 h2 hok
    have hfun : (fun x => ((1 : Int) : ℝ) / (c0 : ℝ) * (1 + ((1 : Int) : ℝ) / (c0 : ℝ) * y x)⁻¹) =
        (fun x => ((c0 : ℝ) + y x)⁻¹) := by
      ext x
      have hc0R : (c0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc0)
      have heq : (c0 : ℝ) * (1 + (c0 : ℝ)⁻¹ * y x) = (c0 : ℝ) + y x := by
        field_simp [hc0R]
      simp only [Int.cast_one, one_div]
      rw [← mul_inv, heq]
    rwa [hfun] at h3

/-! ### Section 3C: Degree-0 and Degree-1 Vanishing Lemmas -/

private lemma monom_zero_eq_zero {d s : Nat} (hd : 1 ≤ d) (hv : validSlot d s) :
    monom d s (0 : Fin 5 → ℝ) = 0 := by
  have hsum : e0Of s + e1Of s + e2Of s + e3Of s + e4Of d s = d := by
    have := hv.2; simp only [e4Of]; omega
  simp only [monom, Pi.zero_apply]
  by_cases h0 : e0Of s ≠ 0
  · simp [zero_pow h0]
  · by_cases h1 : e1Of s ≠ 0
    · simp [zero_pow h1]
    · by_cases h2 : e2Of s ≠ 0
      · simp [zero_pow h2]
      · by_cases h3 : e3Of s ≠ 0
        · simp [zero_pow h3]
        · have h4 : e4Of d s ≠ 0 := by omega
          simp [zero_pow h4]

private lemma normInf_zero : normInf (0 : Fin 5 → ℝ) = 0 := by
  apply le_antisymm
  · rw [normInf_le_iff]; intro i; simp
  · exact normInf_nonneg _

/-- If `f 0 = 0`, then the exact degree-0 coefficient `a 0 0` vanishes. -/
lemma SoundWith.a0_eq_zero_of_eval_zero {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    {a : Fin 8 → Nat → ℝ} (hs : SoundWith t r_real f a) (hf0 : f 0 = 0) :
    a 0 0 = 0 := by
  have hrem := hs.rem_bound 0 (fun i => by simp [hs.r_nonneg])
  rw [hf0, normInf_zero, zero_pow (by decide : 8 ≠ 0), mul_zero] at hrem
  have hsum : (∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s 0) = a 0 0 := by
    rw [Finset.sum_eq_single (0 : Fin 8)]
    · rw [Finset.sum_eq_single 0]
      · have hm0 : monom 0 0 (0 : Fin 5 → ℝ) = 1 := by
          simp [monom, e0Of, e1Of, e2Of, e3Of, e4Of, nat_div_eq, nat_mod_eq]
        change a 0 0 * monom 0 0 0 = a 0 0
        rw [hm0, mul_one]
      · intro s _ hs0
        have hnv : ¬ validSlot 0 s := by
          intro hv; have hr := slot_reconstruct hv.1; have hsum : e0Of s + e1Of s + e2Of s + e3Of s ≤ 0 := hv.2
          simp only [slotIdx, nat_add_eq, nat_mul_eq] at hr; omega
        rw [hs.a_supp 0 s hnv, zero_mul]
      · intro h; exact absurd (Finset.mem_range.mpr (by decide)) h
    · intro d _ hd
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases hv : validSlot d.val s
      · have hd1 : 1 ≤ d.val := by
          have : d.val ≠ 0 := fun h => hd (Fin.ext h); omega
        rw [monom_zero_eq_zero hd1 hv, mul_zero]
      · rw [hs.a_supp d s hv, zero_mul]
    · intro h; exact absurd (Finset.mem_univ 0) h
  rw [hsum, zero_sub, abs_neg] at hrem
  exact abs_nonpos_iff.mp hrem

/-- Helper: axis vector `s • e_i`. -/
private def axisVec (i : Fin 5) (s : ℝ) : Fin 5 → ℝ := fun j => if j = i then s else 0

private lemma normInf_axisVec (i : Fin 5) (s : ℝ) : normInf (axisVec i s) = |s| := by
  apply le_antisymm
  · rw [normInf_le_iff]; intro j
    by_cases h : j = i
    · subst h; simp [axisVec]
    · simp [axisVec, h]
  · have := abs_le_normInf (axisVec i s) i
    simpa [axisVec] using this

private lemma deg1_eval_axisVec {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    {a : Fin 8 → Nat → ℝ} (hs : SoundWith t r_real f a) (i : Fin 5) (s : ℝ) :
    (∑ k ∈ Finset.range N_SLOTS, a 1 k * monom 1 k (axisVec i s)) = a 1 (unitSlot i) * s := by
  rw [Finset.sum_eq_single (unitSlot i)]
  · rw [monom_unitSlot]; simp [axisVec]
  · intro k _ hne
    by_cases hv : validSlot 1 k
    · obtain ⟨j, rfl⟩ := validSlot_one_iff.mp hv
      have hji : j ≠ i := fun h => hne (by rw [h])
      rw [monom_unitSlot]; simp [axisVec, hji]
    · rw [hs.a_supp 1 k hv, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (unitSlot_lt i)) h

private lemma axis_quad_tail_aux {t : HTaylor5} {r_real s fx a1 : ℝ} {P : Fin 8 → ℝ}
    (hs_le : |s| ≤ r_real) (h0 : P 0 = 0) (h1 : P 1 = a1 * s)
    (hdeg : ∀ d : Fin 8, |P d| ≤ (degL1Upper t d : ℝ) / S_REAL * |s| ^ d.val)
    (hrem0 : |fx - ∑ d : Fin 8, P d| ≤ (t.R : ℝ) / S_REAL * |s| ^ 8) :
    |fx - a1 * s| ≤
      ((degL1Upper t 2 : ℝ) / S_REAL +
       (degL1Upper t 3 : ℝ) / S_REAL * r_real +
       (degL1Upper t 4 : ℝ) / S_REAL * r_real ^ 2 +
       (degL1Upper t 5 : ℝ) / S_REAL * r_real ^ 3 +
       (degL1Upper t 6 : ℝ) / S_REAL * r_real ^ 4 +
       (degL1Upper t 7 : ℝ) / S_REAL * r_real ^ 5 +
       (t.R : ℝ) / S_REAL * r_real ^ 6) * s ^ 2 := by
  have hterm : ∀ (d : Fin 8), 2 ≤ d.val →
      |P d| ≤ (degL1Upper t d : ℝ) / S_REAL * r_real ^ (d.val - 2) * s ^ 2 := by
    intro d hd2
    have hpow : |s| ^ d.val ≤ r_real ^ (d.val - 2) * s ^ 2 := by
      have hexp : d.val = (d.val - 2) + 2 := by omega
      conv_lhs => rw [hexp, pow_add, sq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg s) hs_le _) (sq_nonneg s)
    calc |P d|
        ≤ (degL1Upper t d : ℝ) / S_REAL * |s| ^ d.val := hdeg d
      _ ≤ (degL1Upper t d : ℝ) / S_REAL * (r_real ^ (d.val - 2) * s ^ 2) :=
          mul_le_mul_of_nonneg_left hpow (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le)
      _ = (degL1Upper t d : ℝ) / S_REAL * r_real ^ (d.val - 2) * s ^ 2 := by ring
  have hrem : |fx - ∑ d : Fin 8, P d| ≤ (t.R : ℝ) / S_REAL * r_real ^ 6 * s ^ 2 := by
    have hpow8 : |s| ^ 8 ≤ r_real ^ 6 * s ^ 2 := by
      rw [show (8 : Nat) = 6 + 2 from rfl, pow_add, sq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg s) hs_le 6) (sq_nonneg s)
    calc |fx - ∑ d : Fin 8, P d|
        ≤ (t.R : ℝ) / S_REAL * |s| ^ 8 := hrem0
      _ ≤ (t.R : ℝ) / S_REAL * (r_real ^ 6 * s ^ 2) :=
          mul_le_mul_of_nonneg_left hpow8 (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le)
      _ = (t.R : ℝ) / S_REAL * r_real ^ 6 * s ^ 2 := by ring
  have h2 : |P 2| ≤ (degL1Upper t 2 : ℝ) / S_REAL * s ^ 2 := by simpa using hterm 2 (by decide)
  have h3 : |P 3| ≤ (degL1Upper t 3 : ℝ) / S_REAL * r_real * s ^ 2 := by simpa using hterm 3 (by decide)
  have h4 : |P 4| ≤ (degL1Upper t 4 : ℝ) / S_REAL * r_real ^ 2 * s ^ 2 := hterm 4 (by decide)
  have h5 : |P 5| ≤ (degL1Upper t 5 : ℝ) / S_REAL * r_real ^ 3 * s ^ 2 := hterm 5 (by decide)
  have h6 : |P 6| ≤ (degL1Upper t 6 : ℝ) / S_REAL * r_real ^ 4 * s ^ 2 := hterm 6 (by decide)
  have h7 : |P 7| ≤ (degL1Upper t 7 : ℝ) / S_REAL * r_real ^ 5 * s ^ 2 := hterm 7 (by decide)
  set e0 := fx - ∑ d : Fin 8, P d
  have hrem' : |e0| ≤ (t.R : ℝ) / S_REAL * r_real ^ 6 * s ^ 2 := hrem
  have hsplit : fx - a1 * s = e0 + P 2 + P 3 + P 4 + P 5 + P 6 + P 7 := by
    have hsum8 : (∑ d : Fin 8, P d) = a1 * s + P 2 + P 3 + P 4 + P 5 + P 6 + P 7 := by
      rw [Fin.sum_univ_eight, h0, zero_add, h1]
    dsimp only [e0]; rw [hsum8]; ring
  rw [hsplit]
  have htri : |e0 + P 2 + P 3 + P 4 + P 5 + P 6 + P 7| ≤
      |e0| + |P 2| + |P 3| + |P 4| + |P 5| + |P 6| + |P 7| := by
    linarith only [abs_add_le (e0 + P 2 + P 3 + P 4 + P 5 + P 6) (P 7),
      abs_add_le (e0 + P 2 + P 3 + P 4 + P 5) (P 6),
      abs_add_le (e0 + P 2 + P 3 + P 4) (P 5),
      abs_add_le (e0 + P 2 + P 3) (P 4),
      abs_add_le (e0 + P 2) (P 3),
      abs_add_le e0 (P 2)]
  have hMeq : ((degL1Upper t 2 : ℝ) / S_REAL +
      (degL1Upper t 3 : ℝ) / S_REAL * r_real +
      (degL1Upper t 4 : ℝ) / S_REAL * r_real ^ 2 +
      (degL1Upper t 5 : ℝ) / S_REAL * r_real ^ 3 +
      (degL1Upper t 6 : ℝ) / S_REAL * r_real ^ 4 +
      (degL1Upper t 7 : ℝ) / S_REAL * r_real ^ 5 +
      (t.R : ℝ) / S_REAL * r_real ^ 6) * s ^ 2 =
      (degL1Upper t 2 : ℝ) / S_REAL * s ^ 2 +
      (degL1Upper t 3 : ℝ) / S_REAL * r_real * s ^ 2 +
      (degL1Upper t 4 : ℝ) / S_REAL * r_real ^ 2 * s ^ 2 +
      (degL1Upper t 5 : ℝ) / S_REAL * r_real ^ 3 * s ^ 2 +
      (degL1Upper t 6 : ℝ) / S_REAL * r_real ^ 4 * s ^ 2 +
      (degL1Upper t 7 : ℝ) / S_REAL * r_real ^ 5 * s ^ 2 +
      (t.R : ℝ) / S_REAL * r_real ^ 6 * s ^ 2 := by ring
  rw [hMeq]
  linarith only [htri, hrem', h2, h3, h4, h5, h6, h7]

/-- Common quadratic tail bound along coordinate axes when `a 0 0 = 0`. -/
private lemma axis_quad_tail {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    {a : Fin 8 → Nat → ℝ} (hs : SoundWith t r_real f a) (ha0 : a 0 0 = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (i : Fin 5) (s : ℝ), |s| ≤ r_real →
      |f (axisVec i s) - a 1 (unitSlot i) * s| ≤ M * s ^ 2 := by
  set M := (degL1Upper t 2 : ℝ) / S_REAL +
    (degL1Upper t 3 : ℝ) / S_REAL * r_real +
    (degL1Upper t 4 : ℝ) / S_REAL * r_real ^ 2 +
    (degL1Upper t 5 : ℝ) / S_REAL * r_real ^ 3 +
    (degL1Upper t 6 : ℝ) / S_REAL * r_real ^ 4 +
    (degL1Upper t 7 : ℝ) / S_REAL * r_real ^ 5 +
    (t.R : ℝ) / S_REAL * r_real ^ 6
  have hMnn : 0 ≤ M := by
    have hr := hs.r_nonneg
    have hd : ∀ d, (0 : ℝ) ≤ (degL1Upper t d : ℝ) / S_REAL := fun d => div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le
    have hR : (0 : ℝ) ≤ (t.R : ℝ) / S_REAL := div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le
    have := hd 2; have := hd 3; have := hd 4; have := hd 5; have := hd 6; have := hd 7
    positivity
  refine ⟨M, hMnn, fun i s hs_le => ?_⟩
  have hx : ∀ j, |axisVec i s j| ≤ r_real :=
    normInf_le_iff.mp (by rw [normInf_axisVec]; exact hs_le)
  have hdeg0 : (∑ k ∈ Finset.range N_SLOTS, a 0 k * monom 0 k (axisVec i s)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk0 : k = 0
    · subst hk0; rw [ha0, zero_mul]
    · have hnv : ¬ validSlot 0 k := by
        intro hv; have hr := slot_reconstruct hv.1; have hsum : e0Of k + e1Of k + e2Of k + e3Of k ≤ 0 := hv.2
        simp only [slotIdx, nat_add_eq, nat_mul_eq] at hr; omega
      rw [hs.a_supp 0 k hnv, zero_mul]
  exact axis_quad_tail_aux
    (P := fun d => ∑ k ∈ Finset.range N_SLOTS, a d k * monom d.val k (axisVec i s))
    hs_le
    (by rw [show (0 : Fin 8).val = 0 from rfl]; exact hdeg0)
    (by rw [show (1 : Fin 8).val = 1 from rfl]; exact deg1_eval_axisVec hs i s)
    (fun d => by simpa [normInf_axisVec] using hs.abs_deg_le d (axisVec i s))
    (by simpa [normInf_axisVec] using hs.rem_bound (axisVec i s) hx)

/-- If `f 0 = 0` and `|f(s e_i)| ≤ C s^2` along each coordinate axis on `[-r, r]` (`r > 0`),
    then all exact degree-0 and degree-1 coefficients vanish. -/
lemma SoundWith.vanishes_deg01_of_quad {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    {a : Fin 8 → Nat → ℝ} (hs : SoundWith t r_real f a) (hr : 0 < r_real)
    (hf0 : f 0 = 0)
    (hquad : ∀ i : Fin 5, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |s| ≤ r_real →
      |f (fun j => if j = i then s else 0)| ≤ C * s ^ 2) :
    a 0 0 = 0 ∧ ∀ i : Fin 5, a 1 (unitSlot i) = 0 := by
  have ha0 := hs.a0_eq_zero_of_eval_zero hf0
  refine ⟨ha0, fun i => ?_⟩
  obtain ⟨M, hMnn, hM⟩ := axis_quad_tail hs ha0
  obtain ⟨C, hCnn, hC⟩ := hquad i
  by_contra hne
  have hpos : 0 < |a 1 (unitSlot i)| := abs_pos.mpr hne
  set K := C + M + 1
  have hKpos : 0 < K := by linarith
  set s := min r_real (|a 1 (unitSlot i)| / (2 * K))
  have hs_pos : 0 < s := lt_min hr (div_pos hpos (by linarith))
  have hs_le_r : |s| ≤ r_real := by rw [abs_of_pos hs_pos]; exact min_le_left _ _
  have hs_le_K : s ≤ |a 1 (unitSlot i)| / (2 * K) := min_le_right _ _
  have h1 := hM i s hs_le_r
  have h2 := hC s hs_le_r
  have h3 : |a 1 (unitSlot i) * s| ≤ (C + M) * s ^ 2 := by
    have hre : a 1 (unitSlot i) * s = f (axisVec i s) - (f (axisVec i s) - a 1 (unitSlot i) * s) := by ring
    rw [hre]
    have h2' : |f (axisVec i s)| ≤ C * s ^ 2 := h2
    have := abs_sub (f (axisVec i s)) (f (axisVec i s) - a 1 (unitSlot i) * s)
    linarith
  rw [abs_mul, abs_of_pos hs_pos] at h3
  have h4 : |a 1 (unitSlot i)| ≤ (C + M) * s := by nlinarith
  have h5 : (C + M) * s ≤ (C + M) * (|a 1 (unitSlot i)| / (2 * K)) :=
    mul_le_mul_of_nonneg_left hs_le_K (by linarith)
  have h6 : (C + M) * (|a 1 (unitSlot i)| / (2 * K)) < |a 1 (unitSlot i)| := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith : 0 < 2 * K)]
    nlinarith
  linarith

/-- If `f 0 = 0` and all 5 partial derivatives vanish at `0` (`HasDerivAt ... 0 0`) with `r > 0`,
    then all exact degree-0 and degree-1 coefficients vanish. -/
lemma SoundWith.vanishes_deg01_of_hasDerivAt {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    {a : Fin 8 → Nat → ℝ} (hs : SoundWith t r_real f a) (hr : 0 < r_real)
    (hf0 : f 0 = 0)
    (hderiv : ∀ i : Fin 5, HasDerivAt (fun s : ℝ => f (fun j => if j = i then s else 0)) 0 0) :
    a 0 0 = 0 ∧ ∀ i : Fin 5, a 1 (unitSlot i) = 0 := by
  have ha0 := hs.a0_eq_zero_of_eval_zero hf0
  refine ⟨ha0, fun i => ?_⟩
  obtain ⟨M, hMnn, hM⟩ := axis_quad_tail hs ha0
  by_contra hne
  have hpos : 0 < |a 1 (unitSlot i)| := abs_pos.mpr hne
  have hd_i := (hderiv i).tendsto_slope_zero_right
  have hf_zero : f (fun j => if j = i then (0 : ℝ) else 0) = 0 := by
    have h0 : (fun j : Fin 5 => if j = i then (0 : ℝ) else 0) = 0 := by ext j; simp
    rw [h0, hf0]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hd_i (|a 1 (unitSlot i)| / 2) (by linarith)
  set K := M + 1
  have hKpos : 0 < K := by linarith
  set s := min (δ / 2) (min r_real (|a 1 (unitSlot i)| / (4 * K)))
  have hs_pos : 0 < s := lt_min (by linarith) (lt_min hr (div_pos hpos (by linarith)))
  have hs_lt_δ : s < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hs_le_r : |s| ≤ r_real := by
    rw [abs_of_pos hs_pos]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hs_le_K : s ≤ |a 1 (unitSlot i)| / (4 * K) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hslope := hδ (Set.mem_Ioi.mpr hs_pos) (by rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]; exact hs_lt_δ)
  simp only [Real.dist_eq, sub_zero, zero_add, smul_eq_mul, hf_zero] at hslope
  have hf_bd : |f (axisVec i s)| < |a 1 (unitSlot i)| / 2 * s := by
    rw [abs_mul, abs_inv, abs_of_pos hs_pos] at hslope
    have hlt : |f (fun j => if j = i then s else 0)| < |a 1 (unitSlot i)| / 2 * s := by
      have := (inv_mul_lt_iff₀ hs_pos).mp hslope
      linarith
    exact hlt
  have htail := hM i s hs_le_r
  have h3 : |a 1 (unitSlot i) * s| ≤ |f (axisVec i s)| + M * s ^ 2 := by
    have hre : a 1 (unitSlot i) * s = f (axisVec i s) - (f (axisVec i s) - a 1 (unitSlot i) * s) := by ring
    rw [hre]
    have := abs_sub (f (axisVec i s)) (f (axisVec i s) - a 1 (unitSlot i) * s)
    linarith
  rw [abs_mul, abs_of_pos hs_pos] at h3
  have h4 : M * s ^ 2 ≤ |a 1 (unitSlot i)| / 4 * s := by
    have hMs : M * s ≤ |a 1 (unitSlot i)| / 4 := by
      have : M * s ≤ M * (|a 1 (unitSlot i)| / (4 * K)) := mul_le_mul_of_nonneg_left hs_le_K hMnn
      have : M * (|a 1 (unitSlot i)| / (4 * K)) ≤ |a 1 (unitSlot i)| / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by linarith : 0 < 4 * K) (by norm_num : (0 : ℝ) < 4)]
        nlinarith
      linarith
    nlinarith
  nlinarith

end Protect4.HTaylor5

/-! ## Section 4: 20×20 Weighted-Box SOS + Gershgorin/Frobenius Local Positivity Verifier -/

namespace Protect4.HTaylor5

/-- Fixed-point scale `2^32` for certificate entries (`S32 * S32 = SCALE = 2^64`). -/
def S32 : Nat := Nat.shiftLeft 1 32

/-- Real value of `S32 = 2^32`. -/
noncomputable def S32_REAL : ℝ := (S32 : ℝ)

lemma S32_eq : S32 = 2 ^ 32 := by decide

lemma S32_sq_eq_SCALE : S32 * S32 = SCALE := by decide

lemma S32_REAL_pos : (0 : ℝ) < S32_REAL := by
  unfold S32_REAL; exact Nat.cast_pos.mpr (by rw [S32_eq]; exact Nat.two_pow_pos 32)

lemma S32_REAL_sq : S32_REAL * S32_REAL = S_REAL := by
  rw [S32_REAL, ← Nat.cast_mul, S32_sq_eq_SCALE, cast_SCALE]

/-- Certificate data for `checkLocalPos5` (all matrices and scalars in fixed-point scale `S32 = 2^32`). -/
structure LocalPosCert where
  /-- Rows of the SOS factor `C` (each row has length 20, entries scaled by `2^32`; empty = no SOS). -/
  cRows : List (List Int)
  /-- Symmetric 5×5 quadratic core matrix `A2` (scaled by `2^32`). -/
  A2    : Fin 5 → Fin 5 → Int
  /-- Positive quadratic core weight `c` (scaled by `2^32`). -/
  cNum  : Nat
  /-- Non-negative box-quartic weights `β_k = γ c α_k` (scaled by `2^32`). -/
  beta  : Fin 5 → Nat
  /-- 5×5 whitening matrix `W` (scaled by `2^32`; surjectivity proved automatically from `M0 ≻ 0`). -/
  W     : Fin 5 → Fin 5 → Int

/-- Degree (`1` or `2`) of the `p`-th monomial in the 20-element SOS basis `z(x)`. -/
@[inline] def basisDeg (p : Fin 20) : Nat :=
  if p.val < 5 then 1 else 2

/-- Kronecker slot index of the `p`-th monomial in the 20-element SOS basis `z(x)`
    (`0..4` = degree-1 variables `x_i`; `5..19` = degree-2 monomials `x_i x_j` for `i ≤ j`). -/
@[inline] def basisSlot (p : Fin 20) : Nat :=
  match p.val with
  | 0  => 512  | 1  => 64   | 2  => 8    | 3  => 1   | 4  => 0
  | 5  => 1024 | 6  => 576  | 7  => 520  | 8  => 513 | 9  => 512
  | 10 => 128  | 11 => 72   | 12 => 65   | 13 => 64
  | 14 => 16   | 15 => 9    | 16 => 8
  | 17 => 2    | 18 => 1
  | _  => 0

lemma basis_valid (p : Fin 20) : validSlot (basisDeg p) (basisSlot p) := by
  fin_cases p <;> decide

lemma basisDeg_bounds (p : Fin 20) : 1 ≤ basisDeg p ∧ basisDeg p ≤ 2 := by
  fin_cases p <;> decide

/-- Coordinate exponent `e_k` of degree-`d` slot `s` (`k : Fin 5`). -/
@[inline] def expOf (d s : Nat) : Fin 5 → Nat
  | ⟨0, _⟩ => e0Of s
  | ⟨1, _⟩ => e1Of s
  | ⟨2, _⟩ => e2Of s
  | ⟨3, _⟩ => e3Of s
  | ⟨4, _⟩ => e4Of d s

/-- Second-derivative multiplicity `∂_i ∂_j` of the monomial at slot `β + unitSlot i + unitSlot j`. -/
@[inline] def hMult (d β : Nat) (i j : Fin 5) : Nat :=
  if i = j then
    Nat.mul (Nat.add (expOf d β i) 2) (Nat.add (expOf d β i) 1)
  else
    Nat.mul (Nat.add (expOf d β i) 1) (Nat.add (expOf d β j) 1)

lemma hMult_symm (d β : Nat) (i j : Fin 5) : hMult d β i j = hMult d β j i := by
  simp only [hMult, nat_mul_eq, nat_add_eq]
  by_cases h : i = j
  · subst h; rfl
  · have h' : j ≠ i := Ne.symm h
    simp only [h, h', ↓reduceIte, mul_comm]

/-- Second-derivative multiplicity directly from the target exponent vector `e = expOf m s`. -/
private def hessCoeff (m s : Nat) (i j : Fin 5) : Nat :=
  if i = j then expOf m s i * (expOf m s i - 1) else expOf m s i * expOf m s j

private lemma sum_expOf {d s : Nat} (hv : validSlot d s) :
    (∑ k : Fin 5, expOf d s k) = d := by
  rw [Fin.sum_univ_five]
  simp only [expOf, e4Of]
  have := hv.2
  omega

private lemma sum_hessCoeff {m s : Nat} (hv : validSlot m s) :
    (∑ i : Fin 5, ∑ j : Fin 5, hessCoeff m s i j) = m * (m - 1) := by
  have hsum := sum_expOf hv
  have hrow : ∀ i : Fin 5, (∑ j : Fin 5, hessCoeff m s i j) = expOf m s i * (m - 1) := by
    intro i
    have hsplit : (∑ j : Fin 5, hessCoeff m s i j) + expOf m s i =
        ∑ j : Fin 5, expOf m s i * expOf m s j := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
          ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      have hoff : (∑ j ∈ Finset.univ.erase i, hessCoeff m s i j) =
          ∑ j ∈ Finset.univ.erase i, expOf m s i * expOf m s j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
        simp [hessCoeff, hne]
      rw [hoff]
      simp only [hessCoeff, ↓reduceIte]
      cases h : expOf m s i with
      | zero => simp
      | succ k => rw [Nat.add_sub_cancel]; ring
    rw [← Finset.mul_sum, hsum] at hsplit
    cases hm : m with
    | zero =>
      have : expOf 0 s i = 0 := by
        have hle := Finset.single_le_sum (f := expOf 0 s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        rw [hm] at hsum; omega
      simp [hessCoeff, this]
    | succ m' =>
      rw [Nat.add_sub_cancel]
      have hmul : expOf (m' + 1) s i * (m' + 1) = expOf (m' + 1) s i * m' + expOf (m' + 1) s i := by ring
      rw [hm] at hsplit; omega
  simp_rw [hrow, ← Finset.sum_mul, hsum]

private lemma expOf_unitSlot (i k : Fin 5) :
    expOf 1 (unitSlot i) k = if k = i then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> decide

private lemma expOf_add {d1 d2 s1 s2 : Nat} (hd : d1 + d2 ≤ 7)
    (h1 : validSlot d1 s1) (h2 : validSlot d2 s2) (k : Fin 5) :
    expOf (d1 + d2) (s1 + s2) k = expOf d1 s1 k + expOf d2 s2 k := by
  obtain ⟨_, h0, h1e, h2e, h3e, h4e⟩ := validSlot_add hd h1 h2
  fin_cases k <;> simp only [expOf, h0, h1e, h2e, h3e, h4e]

private lemma expOf_step2 {d β : Nat} (hd : d + 2 ≤ 7) (hβ : validSlot d β) (i j k : Fin 5) :
    validSlot (d + 2) (β + unitSlot i + unitSlot j) ∧
    expOf (d + 2) (β + unitSlot i + unitSlot j) k =
      expOf d β k + (if k = i then 1 else 0) + (if k = j then 1 else 0) ∧
    monom (d + 2) (β + unitSlot i + unitSlot j) =
      fun x => monom d β x * x i * x j := by
  have h1 := validSlot_add (by omega : d + 1 ≤ 7) hβ (unitSlot_valid i)
  have h2 := validSlot_add (by omega : (d + 1) + 1 ≤ 7) h1.1 (unitSlot_valid j)
  refine ⟨h2.1, ?_, ?_⟩
  · have e1 := expOf_add (by omega : d + 1 ≤ 7) hβ (unitSlot_valid i) k
    have e2 := expOf_add (by omega : (d + 1) + 1 ≤ 7) h1.1 (unitSlot_valid j) k
    rw [e2, e1, expOf_unitSlot, expOf_unitSlot]
  · ext x
    have m1 := monom_add (by omega : d + 1 ≤ 7) hβ (unitSlot_valid i) x
    have m2 := monom_add (by omega : (d + 1) + 1 ≤ 7) h1.1 (unitSlot_valid j) x
    rw [m2, m1, monom_unitSlot, monom_unitSlot]

private lemma hMult_eq_hessCoeff {d β : Nat} (hd : d + 2 ≤ 7) (hβ : validSlot d β) (i j : Fin 5) :
    hMult d β i j = hessCoeff (d + 2) (β + unitSlot i + unitSlot j) i j := by
  have hi := (expOf_step2 hd hβ i j i).2.1
  have hj := (expOf_step2 hd hβ i j j).2.1
  simp only [hMult, hessCoeff, nat_mul_eq, nat_add_eq]
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte] at hi ⊢
    rw [hi, Nat.add_sub_cancel]
  · have h' : j ≠ i := Ne.symm h
    simp only [h, h', ↓reduceIte, add_zero] at hi hj ⊢
    rw [hi, hj]

lemma slotList_nodup (d : Fin 8) : (slotList d.val).Nodup := by
  have hlt8 : d.val < 8 := d.isLt
  unfold slotList
  rw [List.nodup_flatMap]
  refine ⟨fun e0 he0 => ?_, ?_⟩
  · rw [List.mem_range] at he0
    rw [List.nodup_flatMap]
    refine ⟨fun e1 he1 => ?_, ?_⟩
    · rw [List.mem_range] at he1
      rw [List.nodup_flatMap]
      refine ⟨fun e2 he2 => ?_, ?_⟩
      · rw [List.mem_range] at he2
        refine (List.nodup_range).map_on fun e3 h3 e3' h3' heq => ?_
        rw [List.mem_range] at h3 h3'
        have d1 := slotIdx_decode (e0 := e0) (e1 := e1) (e2 := e2) (e3 := e3)
          (by omega) (by omega) (by omega) (by omega)
        have d2 := slotIdx_decode (e0 := e0) (e1 := e1) (e2 := e2) (e3 := e3')
          (by omega) (by omega) (by omega) (by omega)
        have := congrArg e3Of heq
        rw [d1.2.2.2.2, d2.2.2.2.2] at this; exact this
      · refine List.nodup_range.pairwise_of_forall_ne fun e2 h2 e2' h2' hne => ?_
        rw [List.mem_range] at h2 h2'
        dsimp only [Function.onFun]
        rw [List.disjoint_left]
        intro s hs1 hs2
        simp only [List.mem_map, List.mem_range] at hs1 hs2
        obtain ⟨e3, h3, rfl⟩ := hs1
        obtain ⟨e3', h3', heq⟩ := hs2
        have d1 := slotIdx_decode (e0 := e0) (e1 := e1) (e2 := e2) (e3 := e3)
          (by omega) (by omega) (by omega) (by omega)
        have d2 := slotIdx_decode (e0 := e0) (e1 := e1) (e2 := e2') (e3 := e3')
          (by omega) (by omega) (by omega) (by omega)
        have := congrArg e2Of heq
        rw [d1.2.2.2.1, d2.2.2.2.1] at this; exact hne this.symm
    · refine List.nodup_range.pairwise_of_forall_ne fun e1 h1 e1' h1' hne => ?_
      rw [List.mem_range] at h1 h1'
      dsimp only [Function.onFun]
      rw [List.disjoint_left]
      intro s hs1 hs2
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hs1 hs2
      obtain ⟨e2, h2, e3, h3, rfl⟩ := hs1
      obtain ⟨e2', h2', e3', h3', heq⟩ := hs2
      have d1 := slotIdx_decode (e0 := e0) (e1 := e1) (e2 := e2) (e3 := e3)
        (by omega) (by omega) (by omega) (by omega)
      have d2 := slotIdx_decode (e0 := e0) (e1 := e1') (e2 := e2') (e3 := e3')
        (by omega) (by omega) (by omega) (by omega)
      have := congrArg e1Of heq
      rw [d1.2.2.1, d2.2.2.1] at this; exact hne this.symm
  · refine List.nodup_range.pairwise_of_forall_ne fun e0 h0 e0' h0' hne => ?_
    rw [List.mem_range] at h0 h0'
    dsimp only [Function.onFun]
    rw [List.disjoint_left]
    intro s hs1 hs2
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hs1 hs2
    obtain ⟨e1, h1, e2, h2, e3, h3, rfl⟩ := hs1
    obtain ⟨e1', h1', e2', h2', e3', h3', heq⟩ := hs2
    have d1 := slotIdx_decode (e0 := e0) (e1 := e1) (e2 := e2) (e3 := e3)
      (by omega) (by omega) (by omega) (by omega)
    have d2 := slotIdx_decode (e0 := e0') (e1 := e1') (e2 := e2') (e3 := e3')
      (by omega) (by omega) (by omega) (by omega)
    have := congrArg e0Of heq
    rw [d1.2.1, d2.2.1] at this; exact hne this.symm

lemma sum_range_eq_slotList_sum {d : Fin 8} {g : Nat → ℝ}
    (hsupp : ∀ s, ¬ validSlot d.val s → g s = 0) :
    (∑ s ∈ Finset.range N_SLOTS, g s) = ((slotList d.val).map g).sum := by
  have hset : (slotList d.val).toFinset = (Finset.range N_SLOTS).filter (fun s => validSlot d.val s) := by
    ext s
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range, mem_slotList_iff (by omega : d.val ≤ 7)]
    exact ⟨fun hv => ⟨hv.1, hv⟩, fun h => h.2⟩
  have h1 : (∑ s ∈ Finset.range N_SLOTS, g s) =
      ∑ s ∈ (Finset.range N_SLOTS).filter (fun s => validSlot d.val s), g s := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hns => ?_
    exact hsupp s fun hv => hns (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv.1, hv⟩)
  rw [h1, ← hset, ← List.sum_toFinset g (slotList_nodup d)]

/-- Exact Euler double-derivative decomposition of any homogeneous degree-`m` polynomial (`2 ≤ m ≤ 7`). -/
lemma euler_decomp {m : Fin 8} (hm : 2 ≤ m.val) {c : Nat → ℝ}
    (hsupp : ∀ s, ¬ validSlot m.val s → c s = 0) (x : Fin 5 → ℝ) :
    ((m.val * (m.val - 1) : Nat) : ℝ) * (∑ s ∈ Finset.range N_SLOTS, c s * monom m.val s x) =
    ((slotList (m.val - 2)).map fun β =>
      monom (m.val - 2) β x *
      ∑ i : Fin 5, ∑ j : Fin 5,
        (hMult (m.val - 2) β i j : ℝ) * c (β + unitSlot i + unitSlot j) * x i * x j).sum := by
  set d := m.val - 2
  have hdm : d + 2 = m.val := by omega
  have hd_fin : d < 8 := by omega
  have hnodup_d : (slotList d).Nodup := slotList_nodup ⟨d, hd_fin⟩
  have hnodup_m : (slotList m.val).Nodup := slotList_nodup m
  have hmem_d : ∀ β, β ∈ (slotList d).toFinset ↔ validSlot d β := by
    intro β; rw [List.mem_toFinset, mem_slotList_iff (by omega)]
  have hmem_m : ∀ s, s ∈ (slotList m.val).toFinset ↔ validSlot m.val s := by
    intro s; rw [List.mem_toFinset, mem_slotList_iff (by omega)]
  rw [sum_range_eq_slotList_sum (d := m) (fun s hnv => by rw [hsupp s hnv, zero_mul])]
  rw [← List.sum_toFinset _ hnodup_m, ← List.sum_toFinset _ hnodup_d]
  have hrhs_rew : (∑ β ∈ (slotList d).toFinset,
        monom d β x * ∑ i : Fin 5, ∑ j : Fin 5,
          (hMult d β i j : ℝ) * c (β + unitSlot i + unitSlot j) * x i * x j) =
      ∑ i : Fin 5, ∑ j : Fin 5, ∑ β ∈ (slotList d).toFinset,
        (hessCoeff m.val (β + unitSlot i + unitSlot j) i j : ℝ) *
        c (β + unitSlot i + unitSlot j) * monom m.val (β + unitSlot i + unitSlot j) x := by
    have hinner : ∀ β ∈ (slotList d).toFinset,
        monom d β x * (∑ i : Fin 5, ∑ j : Fin 5,
          (hMult d β i j : ℝ) * c (β + unitSlot i + unitSlot j) * x i * x j) =
        ∑ i : Fin 5, ∑ j : Fin 5,
          (hessCoeff m.val (β + unitSlot i + unitSlot j) i j : ℝ) *
          c (β + unitSlot i + unitSlot j) * monom m.val (β + unitSlot i + unitSlot j) x := by
      intro β hβm
      have hβ := (hmem_d β).mp hβm
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hstep := expOf_step2 (by omega : d + 2 ≤ 7) hβ i j 0
      have hhm := hMult_eq_hessCoeff (by omega : d + 2 ≤ 7) hβ i j
      have hmon : monom (d + 2) (β + unitSlot i + unitSlot j) x = monom d β x * x i * x j :=
        congrFun hstep.2.2 x
      rw [hdm] at hhm hmon
      rw [hhm, hmon]; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hrhs_rew]
  have hshift : ∀ (i j : Fin 5),
      (∑ β ∈ (slotList d).toFinset,
        (hessCoeff m.val (β + unitSlot i + unitSlot j) i j : ℝ) *
        c (β + unitSlot i + unitSlot j) * monom m.val (β + unitSlot i + unitSlot j) x) =
      ∑ s ∈ (slotList m.val).toFinset,
        (hessCoeff m.val s i j : ℝ) * c s * monom m.val s x := by
    intro i j
    set F : Nat → ℝ := fun s => (hessCoeff m.val s i j : ℝ) * c s * monom m.val s x
    have hsub : ((slotList d).toFinset.image (fun β => β + unitSlot i + unitSlot j)) ⊆ (slotList m.val).toFinset := by
      intro s hs
      obtain ⟨β, hβm, rfl⟩ := Finset.mem_image.mp hs
      have hβ := (hmem_d β).mp hβm
      rw [hmem_m, ← hdm]
      exact (expOf_step2 (by omega : d + 2 ≤ 7) hβ i j 0).1
    have hinj : ∀ β₁ ∈ (slotList d).toFinset, ∀ β₂ ∈ (slotList d).toFinset,
        β₁ + unitSlot i + unitSlot j = β₂ + unitSlot i + unitSlot j → β₁ = β₂ := by
      intro _ _ _ _ h; omega
    change ∑ β ∈ (slotList d).toFinset, F (β + unitSlot i + unitSlot j) = (slotList m.val).toFinset.sum F
    rw [← Finset.sum_image hinj]
    refine Finset.sum_subset hsub fun s hsm hs_not => ?_
    have hs := (hmem_m s).mp hsm
    suffices h0 : hessCoeff m.val s i j = 0 by simp [F, h0]
    by_contra hne
    apply hs_not
    rw [Finset.mem_image]
    -- Show β := s - unitSlot i - unitSlot j is valid at degree d and shifts back to s!
    have hexp_ge : (i = j → 2 ≤ expOf m.val s i) ∧ (i ≠ j → 1 ≤ expOf m.val s i ∧ 1 ≤ expOf m.val s j) := by
      simp only [hessCoeff] at hne
      constructor
      · intro hij; subst hij; simp only [↓reduceIte] at hne
        have h1 : expOf m.val s i ≠ 0 := left_ne_zero_of_mul hne
        have h2 : expOf m.val s i - 1 ≠ 0 := right_ne_zero_of_mul hne
        omega
      · intro hij; simp only [hij, ↓reduceIte] at hne
        have h1 : expOf m.val s i ≠ 0 := left_ne_zero_of_mul hne
        have h2 : expOf m.val s j ≠ 0 := right_ne_zero_of_mul hne
        omega
    set e0' := e0Of s - (if (0 : Fin 5) = i then 1 else 0) - (if (0 : Fin 5) = j then 1 else 0)
    set e1' := e1Of s - (if (1 : Fin 5) = i then 1 else 0) - (if (1 : Fin 5) = j then 1 else 0)
    set e2' := e2Of s - (if (2 : Fin 5) = i then 1 else 0) - (if (2 : Fin 5) = j then 1 else 0)
    set e3' := e3Of s - (if (3 : Fin 5) = i then 1 else 0) - (if (3 : Fin 5) = j then 1 else 0)
    set β := slotIdx e0' e1' e2' e3'
    have hrec := slot_reconstruct hs.1
    have hsum_s := hs.2
    have hge : ∀ k : Fin 5, (if k = i then 1 else 0) + (if k = j then 1 else 0) ≤ expOf m.val s k := by
      intro k
      by_cases hki : k = i
      · subst hki
        by_cases hij : k = j
        · subst hij; simpa using hexp_ge.1 rfl
        · simpa [hij] using (hexp_ge.2 hij).1
      · by_cases hkj : k = j
        · subst hkj; simpa [hki] using (hexp_ge.2 (Ne.symm hki)).2
        · simp [hki, hkj]
    have hge0 : (if (0 : Fin 5) = i then 1 else 0) + (if (0 : Fin 5) = j then 1 else 0) ≤ e0Of s := hge 0
    have hge1 : (if (1 : Fin 5) = i then 1 else 0) + (if (1 : Fin 5) = j then 1 else 0) ≤ e1Of s := hge 1
    have hge2 : (if (2 : Fin 5) = i then 1 else 0) + (if (2 : Fin 5) = j then 1 else 0) ≤ e2Of s := hge 2
    have hge3 : (if (3 : Fin 5) = i then 1 else 0) + (if (3 : Fin 5) = j then 1 else 0) ≤ e3Of s := hge 3
    have hge4 : (if (4 : Fin 5) = i then 1 else 0) + (if (4 : Fin 5) = j then 1 else 0) ≤ e4Of m.val s := hge 4
    have hdec := slotIdx_decode (e0 := e0') (e1 := e1') (e2 := e2') (e3 := e3')
      (by omega) (by omega) (by omega) (by omega)
    have hind_sum : ∀ k : Fin 5,
        (if (0 : Fin 5) = k then 1 else 0) + (if (1 : Fin 5) = k then 1 else 0) +
        (if (2 : Fin 5) = k then 1 else 0) + (if (3 : Fin 5) = k then 1 else 0) +
        (if (4 : Fin 5) = k then 1 else 0) = 1 := fun k => by fin_cases k <;> decide
    have hunit_eq : ∀ k : Fin 5,
        unitSlot k = (if (0 : Fin 5) = k then 1 else 0) * 512 +
          (if (1 : Fin 5) = k then 1 else 0) * 64 +
          (if (2 : Fin 5) = k then 1 else 0) * 8 +
          (if (3 : Fin 5) = k then 1 else 0) := fun k => by fin_cases k <;> decide
    have hβ_val : validSlot d β := by
      refine ⟨hdec.1, ?_⟩
      rw [hdec.2.1, hdec.2.2.1, hdec.2.2.2.1, hdec.2.2.2.2]
      have hi1 := hind_sum i; have hj1 := hind_sum j
      simp only [e4Of] at hge4
      omega
    have hβ_shift : β + unitSlot i + unitSlot j = s := by
      rw [← hrec]
      simp only [β, slotIdx, nat_add_eq, nat_mul_eq, hunit_eq i, hunit_eq j]
      dsimp only [e0', e1', e2', e3']
      omega
    exact ⟨β, (hmem_d β).mpr hβ_val, hβ_shift⟩
  simp_rw [hshift]
  have hswap : (∑ i : Fin 5, ∑ j : Fin 5, ∑ s ∈ (slotList m.val).toFinset,
        (hessCoeff m.val s i j : ℝ) * c s * monom m.val s x) =
      ∑ s ∈ (slotList m.val).toFinset, ∑ i : Fin 5, ∑ j : Fin 5,
        (hessCoeff m.val s i j : ℝ) * c s * monom m.val s x := by
    have h1 : ∀ i : Fin 5, (∑ j : Fin 5, ∑ s ∈ (slotList m.val).toFinset,
          (hessCoeff m.val s i j : ℝ) * c s * monom m.val s x) =
        ∑ s ∈ (slotList m.val).toFinset, ∑ j : Fin 5,
          (hessCoeff m.val s i j : ℝ) * c s * monom m.val s x := fun _ => Finset.sum_comm
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hswap]
  trans ∑ s ∈ (slotList m.val).toFinset,
      (∑ i : Fin 5, ∑ j : Fin 5, (hessCoeff m.val s i j : ℝ)) * (c s * monom m.val s x)
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hsm => ?_
    have hs := (hmem_m s).mp hsm
    have hsc : (∑ i : Fin 5, ∑ j : Fin 5, (hessCoeff m.val s i j : ℝ)) = ((m.val * (m.val - 1) : Nat) : ℝ) := by
      exact_mod_cast sum_hessCoeff hs
    rw [hsc]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring

/-- Gershgorin lower bound on a symmetric 5×5 quadratic form. -/
lemma quad_form_gersh_lower {M : Fin 5 → Fin 5 → ℝ} (hsym : ∀ a b, M a b = M b a)
    {lmin : ℝ} (hgersh : ∀ a : Fin 5, lmin ≤ M a a - ∑ b ∈ Finset.univ.erase a, |M a b|)
    (w : Fin 5 → ℝ) :
    lmin * (∑ a : Fin 5, (w a) ^ 2) ≤ ∑ a : Fin 5, ∑ b : Fin 5, M a b * w a * w b := by
  have hbound : ∀ a b : Fin 5, a ≠ b → -|M a b| * ((w a) ^ 2 + (w b) ^ 2) / 2 ≤ M a b * w a * w b := by
    intro a b _
    have h1 : |M a b * w a * w b| ≤ |M a b| * ((w a) ^ 2 + (w b) ^ 2) / 2 := by
      have hsq : 2 * (|w a| * |w b|) ≤ (w a) ^ 2 + (w b) ^ 2 := by
        have := sq_nonneg (|w a| - |w b|)
        rw [sub_sq, sq_abs, sq_abs] at this; linarith
      rw [abs_mul, abs_mul]
      have := mul_le_mul_of_nonneg_left hsq (abs_nonneg (M a b))
      linarith
    have := neg_abs_le (M a b * w a * w b)
    linarith
  have hstep : ∀ a : Fin 5,
      M a a * (w a) ^ 2 - ∑ b ∈ Finset.univ.erase a, |M a b| * ((w a) ^ 2 + (w b) ^ 2) / 2
      ≤ ∑ b : Fin 5, M a b * w a * w b := by
    intro a
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hdiag : M a a * w a * w a = M a a * (w a) ^ 2 := by ring
    rw [hdiag, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine add_le_add (le_refl _) (Finset.sum_le_sum fun b hb => ?_)
    have hne : a ≠ b := Ne.symm (Finset.mem_erase.mp hb).1
    have := hbound a b hne
    linarith
  have hsum_off : (∑ a : Fin 5, ∑ b ∈ Finset.univ.erase a, |M a b| * ((w a) ^ 2 + (w b) ^ 2) / 2) =
      ∑ a : Fin 5, (∑ b ∈ Finset.univ.erase a, |M a b|) * (w a) ^ 2 := by
    have hsplit : ∀ a : Fin 5,
        (∑ b ∈ Finset.univ.erase a, |M a b| * ((w a) ^ 2 + (w b) ^ 2) / 2) =
        (∑ b ∈ Finset.univ.erase a, |M a b| * (w a) ^ 2 / 2) +
        (∑ b ∈ Finset.univ.erase a, |M a b| * (w b) ^ 2 / 2) := by
      intro a; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap : (∑ a : Fin 5, ∑ b ∈ Finset.univ.erase a, |M a b| * (w b) ^ 2 / 2) =
        ∑ a : Fin 5, ∑ b ∈ Finset.univ.erase a, |M a b| * (w a) ^ 2 / 2 := by
      have h1 : ∀ a : Fin 5, (∑ b ∈ Finset.univ.erase a, |M a b| * (w b) ^ 2 / 2) =
          ∑ b : Fin 5, if b = a then 0 else |M a b| * (w b) ^ 2 / 2 := fun a => by
        symm; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun b hb => by simp [(Finset.mem_erase.mp hb).1]
      have h2 : ∀ a : Fin 5, (∑ b ∈ Finset.univ.erase a, |M a b| * (w a) ^ 2 / 2) =
          ∑ b : Fin 5, if b = a then 0 else |M a b| * (w a) ^ 2 / 2 := fun a => by
        symm; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun b hb => by simp [(Finset.mem_erase.mp hb).1]
      simp_rw [h1, h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      by_cases h : a = b
      · subst h; simp
      · have h' : b ≠ a := Ne.symm h
        simp [h, h', hsym a b]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => by ring
  calc lmin * (∑ a : Fin 5, (w a) ^ 2)
      = ∑ a : Fin 5, lmin * (w a) ^ 2 := Finset.mul_sum ..
    _ ≤ ∑ a : Fin 5, (M a a - ∑ b ∈ Finset.univ.erase a, |M a b|) * (w a) ^ 2 :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hgersh a) (sq_nonneg _)
    _ = (∑ a : Fin 5, M a a * (w a) ^ 2) -
        ∑ a : Fin 5, (∑ b ∈ Finset.univ.erase a, |M a b|) * (w a) ^ 2 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
    _ = (∑ a : Fin 5, M a a * (w a) ^ 2) -
        ∑ a : Fin 5, ∑ b ∈ Finset.univ.erase a, |M a b| * ((w a) ^ 2 + (w b) ^ 2) / 2 := by
        rw [hsum_off]
    _ = ∑ a : Fin 5, (M a a * (w a) ^ 2 -
        ∑ b ∈ Finset.univ.erase a, |M a b| * ((w a) ^ 2 + (w b) ^ 2) / 2) := by
        rw [Finset.sum_sub_distrib]
    _ ≤ ∑ a : Fin 5, ∑ b : Fin 5, M a b * w a * w b := Finset.sum_le_sum fun a _ => hstep a

/-- Gershgorin upper bound on a symmetric non-negative 5×5 matrix applied to `(|w_a|)`. -/
lemma quad_form_gersh_upper {U : Fin 5 → Fin 5 → ℝ} (hnn : ∀ a b, 0 ≤ U a b)
    (hsym : ∀ a b, U a b = U b a) {G : ℝ} (hG : ∀ a : Fin 5, (∑ b : Fin 5, U a b) ≤ G)
    (w : Fin 5 → ℝ) :
    (∑ a : Fin 5, ∑ b : Fin 5, U a b * |w a| * |w b|) ≤ G * (∑ a : Fin 5, (w a) ^ 2) := by
  have h1 : (∑ a : Fin 5, ∑ b : Fin 5, U a b * |w a| * |w b|) ≤
      ∑ a : Fin 5, ∑ b : Fin 5, U a b * ((w a) ^ 2 + (w b) ^ 2) / 2 := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    have hsq : 2 * (|w a| * |w b|) ≤ (w a) ^ 2 + (w b) ^ 2 := by
      have := sq_nonneg (|w a| - |w b|)
      rw [sub_sq, sq_abs, sq_abs] at this; linarith
    have := mul_le_mul_of_nonneg_left hsq (hnn a b)
    linarith
  have h2 : (∑ a : Fin 5, ∑ b : Fin 5, U a b * ((w a) ^ 2 + (w b) ^ 2) / 2) =
      ∑ a : Fin 5, (∑ b : Fin 5, U a b) * (w a) ^ 2 := by
    have hsplit : ∀ a : Fin 5,
        (∑ b : Fin 5, U a b * ((w a) ^ 2 + (w b) ^ 2) / 2) =
        (∑ b : Fin 5, U a b * (w a) ^ 2 / 2) + (∑ b : Fin 5, U a b * (w b) ^ 2 / 2) := by
      intro a; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap : (∑ a : Fin 5, ∑ b : Fin 5, U a b * (w b) ^ 2 / 2) =
        ∑ a : Fin 5, ∑ b : Fin 5, U a b * (w a) ^ 2 / 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [hsym a b]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => by ring
  calc (∑ a : Fin 5, ∑ b : Fin 5, U a b * |w a| * |w b|)
      ≤ ∑ a : Fin 5, (∑ b : Fin 5, U a b) * (w a) ^ 2 := h2 ▸ h1
    _ ≤ ∑ a : Fin 5, G * (w a) ^ 2 :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hG a) (sq_nonneg _)
    _ = G * (∑ a : Fin 5, (w a) ^ 2) := (Finset.mul_sum ..).symm

/-- Frobenius upper bound on a 5×5 matrix applied to `(|w_a|)` (zero `Real.sqrt`!). -/
lemma quad_form_frob_upper {U : Fin 5 → Fin 5 → ℝ}
    {F : ℝ} (hFnn : 0 ≤ F) (hF : (∑ a : Fin 5, ∑ b : Fin 5, (U a b) ^ 2) ≤ F ^ 2)
    (w : Fin 5 → ℝ) :
    (∑ a : Fin 5, ∑ b : Fin 5, U a b * |w a| * |w b|) ≤ F * (∑ a : Fin 5, (w a) ^ 2) := by
  set S := ∑ a : Fin 5, ∑ b : Fin 5, U a b * |w a| * |w b|
  set N2 := ∑ a : Fin 5, (w a) ^ 2
  have hN2 : 0 ≤ N2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS_sq : S ^ 2 ≤ (∑ a : Fin 5, ∑ b : Fin 5, (U a b) ^ 2) * N2 ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 5 × Fin 5))
      (fun p => U p.1 p.2) (fun p => |w p.1| * |w p.2|)
    have hlhs : (∑ p : Fin 5 × Fin 5, U p.1 p.2 * (|w p.1| * |w p.2|)) = S := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hrhs1 : (∑ p : Fin 5 × Fin 5, (U p.1 p.2) ^ 2) = ∑ a : Fin 5, ∑ b : Fin 5, (U a b) ^ 2 :=
      Fintype.sum_prod_type _
    have hrhs2 : (∑ p : Fin 5 × Fin 5, (|w p.1| * |w p.2|) ^ 2) = N2 ^ 2 := by
      rw [Fintype.sum_prod_type]
      have hsq : ∀ a b : Fin 5, (|w a| * |w b|) ^ 2 = (w a) ^ 2 * (w b) ^ 2 := fun a b => by
        rw [mul_pow, sq_abs, sq_abs]
      simp_rw [hsq, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [pow_two]
    rw [hlhs, hrhs1, hrhs2] at hcs
    exact hcs
  have hle_sq : S ^ 2 ≤ (F * N2) ^ 2 := by
    rw [mul_pow]
    exact le_trans hS_sq (mul_le_mul_of_nonneg_right hF (sq_nonneg N2))
  exact le_of_sq_le_sq hle_sq (mul_nonneg hFnn hN2)

/-- Automatic surjectivity of `W` on `ℝ^5` whenever `W^T A W` is strictly positive definite! -/
lemma surjective_of_quad_pos {W A : Fin 5 → Fin 5 → ℝ}
    (hpos : ∀ w : Fin 5 → ℝ, (∃ a, w a ≠ 0) →
      0 < ∑ i : Fin 5, ∑ j : Fin 5, A i j * (∑ a : Fin 5, W i a * w a) * (∑ b : Fin 5, W j b * w b)) :
    ∀ x : Fin 5 → ℝ, ∃ w : Fin 5 → ℝ, ∀ i : Fin 5, x i = ∑ a : Fin 5, W i a * w a := by
  let L : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) := Matrix.mulVecLin W
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    by_contra hne
    have hex : ∃ a, w a ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    have hgt := hpos w hex
    have hzero : ∀ i, (∑ a : Fin 5, W i a * w a) = 0 := fun i => by
      have h1 : (Matrix.mulVec W w) i = 0 := congrFun hw i
      simpa [Matrix.mulVec, dotProduct] using h1
    simp [hzero] at hgt
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  intro x
  obtain ⟨w, hw⟩ := hsurj x
  refine ⟨w, fun i => ?_⟩
  have h1 : (Matrix.mulVec W w) i = x i := congrFun hw i
  simpa [Matrix.mulVec, dotProduct] using h1.symm

/-! ### Section 4B: `Mat5`, 20×20 SOS Subtraction, `checkLocalPos5` & Soundness -/

/-- Unboxed 5-element vector for O(1) kernel evaluation without list traversal. -/
structure Vec5 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α

@[inline] def Vec5.get {α : Type} (v : Vec5 α) : Fin 5 → α
  | ⟨0, _⟩ => v.v0
  | ⟨1, _⟩ => v.v1
  | ⟨2, _⟩ => v.v2
  | ⟨3, _⟩ => v.v3
  | ⟨4, _⟩ => v.v4

@[inline] def Vec5.ofFn {α : Type} (f : Fin 5 → α) : Vec5 α :=
  ⟨f 0, f 1, f 2, f 3, f 4⟩

lemma Vec5.get_ofFn {α : Type} (f : Fin 5 → α) (i : Fin 5) : (Vec5.ofFn f).get i = f i := by
  fin_cases i <;> rfl

/-- Unboxed 5×5 matrix for fast memoized pure-kernel linear algebra. -/
abbrev Mat5 (α : Type) := Vec5 (Vec5 α)

@[inline] def Mat5.get {α : Type} (M : Mat5 α) (i j : Fin 5) : α :=
  (Vec5.get M i).get j

@[inline] def Mat5.ofFn {α : Type} (f : Fin 5 → Fin 5 → α) : Mat5 α :=
  Vec5.ofFn fun i => Vec5.ofFn fun j => f i j

lemma Mat5.get_ofFn {α : Type} (f : Fin 5 → Fin 5 → α) (i j : Fin 5) :
    Mat5.get (Mat5.ofFn f) i j = f i j := by
  simp only [Mat5.get, Mat5.ofFn, Vec5.get_ofFn]

/-- Build a symmetric `Mat5` by evaluating `f` only on the 15 upper-triangular pairs `i ≤ j`. -/
@[inline] def Mat5.ofSym {α : Type} (f : Fin 5 → Fin 5 → α) : Mat5 α :=
  let a00 := f 0 0; let a01 := f 0 1; let a02 := f 0 2; let a03 := f 0 3; let a04 := f 0 4
  let a11 := f 1 1; let a12 := f 1 2; let a13 := f 1 3; let a14 := f 1 4
  let a22 := f 2 2; let a23 := f 2 3; let a24 := f 2 4
  let a33 := f 3 3; let a34 := f 3 4
  let a44 := f 4 4
  ⟨⟨a00, a01, a02, a03, a04⟩,
   ⟨a01, a11, a12, a13, a14⟩,
   ⟨a02, a12, a22, a23, a24⟩,
   ⟨a03, a13, a23, a33, a34⟩,
   ⟨a04, a14, a24, a34, a44⟩⟩

lemma Mat5.get_ofSym {α : Type} {f : Fin 5 → Fin 5 → α} (hsym : ∀ i j, f i j = f j i)
    (i j : Fin 5) : Mat5.get (Mat5.ofSym f) i j = f i j := by
  fin_cases i <;> fin_cases j <;> simp only [Mat5.get, Mat5.ofSym, Vec5.get] <;>
    first | rfl | exact hsym _ _

lemma Mat5.ofSym_symm {α : Type} (f : Fin 5 → Fin 5 → α) (i j : Fin 5) :
    Mat5.get (Mat5.ofSym f) i j = Mat5.get (Mat5.ofSym f) j i := by
  fin_cases i <;> fin_cases j <;> rfl

def Mat5.zeroNat : Mat5 Nat := Mat5.ofFn fun _ _ => 0

@[inline] def Mat5.addNat (A B : Mat5 Nat) : Mat5 Nat :=
  Mat5.ofFn fun i j => Nat.add (Mat5.get A i j) (Mat5.get B i j)

lemma Mat5.get_addNat (A B : Mat5 Nat) (i j : Fin 5) :
    Mat5.get (Mat5.addNat A B) i j = Mat5.get A i j + Mat5.get B i j := by
  rw [Mat5.addNat, Mat5.get_ofFn, nat_add_eq]

/-- Symmetric-only 5×5 `Nat` addition (evaluates only the 15 upper-triangular entries). -/
@[inline] def Mat5.addNatSym (A B : Mat5 Nat) : Mat5 Nat :=
  Mat5.ofSym fun i j => Nat.add (Mat5.get A i j) (Mat5.get B i j)

lemma Mat5.get_addNatSym {A B : Mat5 Nat}
    (hA : ∀ i j, Mat5.get A i j = Mat5.get A j i)
    (hB : ∀ i j, Mat5.get B i j = Mat5.get B j i) (i j : Fin 5) :
    Mat5.get (Mat5.addNatSym A B) i j = Mat5.get A i j + Mat5.get B i j := by
  unfold Mat5.addNatSym
  rw [Mat5.get_ofSym (fun a b => by rw [hA a b, hB a b]), nat_add_eq]

lemma Mat5.addNatSym_symm (A B : Mat5 Nat) (i j : Fin 5) :
    Mat5.get (Mat5.addNatSym A B) i j = Mat5.get (Mat5.addNatSym A B) j i :=
  Mat5.ofSym_symm _ i j

@[inline] private def sum5Int (f : Fin 5 → Int) : Int :=
  Int.add (Int.add (Int.add (Int.add (f 0) (f 1)) (f 2)) (f 3)) (f 4)

private lemma sum5Int_eq (f : Fin 5 → Int) : sum5Int f = ∑ i : Fin 5, f i := by
  unfold sum5Int; rw [Fin.sum_univ_five]; rfl

/-- Symmetric congruence `W^T * B * W` using pre-unboxed `wM = Mat5.ofFn W` and 15 upper-triangular entries. -/
def conjWTBWSym (wM : Mat5 Int) (B : Mat5 Int) : Mat5 Int :=
  let bw : Mat5 Int := Mat5.ofFn fun i b =>
    sum5Int fun j => Int.mul (Mat5.get B i j) (Mat5.get wM j b)
  Mat5.ofSym fun a b =>
    sum5Int fun i => Int.mul (Mat5.get wM i a) (Mat5.get bw i b)

lemma conjWTBWSym_get (W : Fin 5 → Fin 5 → Int) {B : Mat5 Int}
    (hsym : ∀ i j, Mat5.get B i j = Mat5.get B j i) (a b : Fin 5) :
    Mat5.get (conjWTBWSym (Mat5.ofFn W) B) a b =
      ∑ i : Fin 5, ∑ j : Fin 5, W i a * Mat5.get B i j * W j b := by
  unfold conjWTBWSym; dsimp only
  have hsymOut : ∀ p q : Fin 5,
      (sum5Int fun i => Int.mul (Mat5.get (Mat5.ofFn W) i p)
        (Mat5.get (Mat5.ofFn fun i b => sum5Int fun j => Int.mul (Mat5.get B i j) (Mat5.get (Mat5.ofFn W) j b)) i q)) =
      (sum5Int fun i => Int.mul (Mat5.get (Mat5.ofFn W) i q)
        (Mat5.get (Mat5.ofFn fun i b => sum5Int fun j => Int.mul (Mat5.get B i j) (Mat5.get (Mat5.ofFn W) j b)) i p)) := by
    intro p q
    simp only [sum5Int_eq, Mat5.get_ofFn]
    have hmul : ∀ i : Fin 5, Int.mul (W i p) (∑ j : Fin 5, Int.mul (Mat5.get B i j) (W j q)) =
        ∑ j : Fin 5, W i p * Mat5.get B i j * W j q := fun i => by
      change W i p * ∑ j : Fin 5, Mat5.get B i j * W j q = _
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have hmul2 : ∀ i : Fin 5, Int.mul (W i q) (∑ j : Fin 5, Int.mul (Mat5.get B i j) (W j p)) =
        ∑ j : Fin 5, W i q * Mat5.get B i j * W j p := fun i => by
      change W i q * ∑ j : Fin 5, Mat5.get B i j * W j p = _
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hmul, hmul2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hsym i j]; ring
  rw [Mat5.get_ofSym hsymOut]
  simp only [sum5Int_eq, Mat5.get_ofFn]
  refine Finset.sum_congr rfl fun i _ => ?_
  change W i a * ∑ j : Fin 5, Mat5.get B i j * W j b = _
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring

/-- Unrolled 5-term sum for zero-closure kernel evaluation. -/
@[inline] def sum5 {α : Type} [Add α] (f : Fin 5 → α) : α :=
  (((f 0 + f 1) + f 2) + f 3) + f 4

lemma sum5_eq {α : Type} [AddCommMonoid α] (f : Fin 5 → α) : sum5 f = ∑ i : Fin 5, f i :=
  (Fin.sum_univ_five f).symm

/-- Exact congruence `W^T * B * W` on `Mat5 Int`, memoizing `BW = B * W` in O(5³) ops. -/
def conjWTBW (W : Fin 5 → Fin 5 → Int) (B : Mat5 Int) : Mat5 Int :=
  let bw : Mat5 Int := Mat5.ofFn fun i b => sum5 fun j => Mat5.get B i j * W j b
  Mat5.ofFn fun a b => sum5 fun i => W i a * Mat5.get bw i b

lemma conjWTBW_get (W : Fin 5 → Fin 5 → Int) (B : Mat5 Int) (a b : Fin 5) :
    Mat5.get (conjWTBW W B) a b =
      ∑ i : Fin 5, ∑ j : Fin 5, W i a * Mat5.get B i j * W j b := by
  simp only [conjWTBW, Mat5.get_ofFn, sum5_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma conjWTBW_symm (W : Fin 5 → Fin 5 → Int) {B : Mat5 Int}
    (hsym : ∀ i j, Mat5.get B i j = Mat5.get B j i) (a b : Fin 5) :
    Mat5.get (conjWTBW W B) a b = Mat5.get (conjWTBW W B) b a := by
  rw [conjWTBW_get, conjWTBW_get, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hsym i j]; ring

/-- Non-negative congruence `|W|^T * B * |W|` on `Mat5 Nat`, memoized in O(5³) ops. -/
def conjAbsWTBW (W : Fin 5 → Fin 5 → Int) (B : Mat5 Nat) : Mat5 Nat :=
  let wAbs : Mat5 Nat := Mat5.ofFn fun i a => (W i a).natAbs
  let bw : Mat5 Nat := Mat5.ofFn fun i b => sum5 fun j => Nat.mul (Mat5.get B i j) (Mat5.get wAbs j b)
  Mat5.ofFn fun a b => sum5 fun i => Nat.mul (Mat5.get wAbs i a) (Mat5.get bw i b)

lemma conjAbsWTBW_get (W : Fin 5 → Fin 5 → Int) (B : Mat5 Nat) (a b : Fin 5) :
    Mat5.get (conjAbsWTBW W B) a b =
      ∑ i : Fin 5, ∑ j : Fin 5, (W i a).natAbs * Mat5.get B i j * (W j b).natAbs := by
  simp only [conjAbsWTBW, Mat5.get_ofFn, sum5_eq, nat_mul_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma conjAbsWTBW_symm (W : Fin 5 → Fin 5 → Int) {B : Mat5 Nat}
    (hsym : ∀ i j, Mat5.get B i j = Mat5.get B j i) (a b : Fin 5) :
    Mat5.get (conjAbsWTBW W B) a b = Mat5.get (conjAbsWTBW W B) b a := by
  rw [conjAbsWTBW_get, conjAbsWTBW_get, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hsym i j]; ring

/-- Exact Gershgorin lower bound on a symmetric `Mat5 Int`. -/
def gershLower5 (M : Mat5 Int) : Int :=
  let row := fun a : Fin 5 =>
    Mat5.get M a a - sum5 fun b => if b == a then (0 : Int) else ((Mat5.get M a b).natAbs : Int)
  min (row 0) (min (row 1) (min (row 2) (min (row 3) (row 4))))

lemma gershLower5_le (M : Mat5 Int) (a : Fin 5) :
    (gershLower5 M : ℝ) ≤
      ((Mat5.get M a a : Int) : ℝ) - ∑ b ∈ Finset.univ.erase a, |((Mat5.get M a b : Int) : ℝ)| := by
  have hmin : gershLower5 M ≤
      Mat5.get M a a - sum5 fun b => if b == a then (0 : Int) else ((Mat5.get M a b).natAbs : Int) := by
    unfold gershLower5; dsimp only
    fin_cases a
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hcast : (gershLower5 M : ℝ) ≤
      ((Mat5.get M a a : Int) : ℝ) -
      ∑ b : Fin 5, ((if b == a then (0 : Int) else ((Mat5.get M a b).natAbs : Int)) : ℝ) := by
    rw [sum5_eq] at hmin
    have hR : (gershLower5 M : ℝ) ≤
        ((Mat5.get M a a - ∑ b : Fin 5, if b == a then (0 : Int) else ((Mat5.get M a b).natAbs : Int) : Int) : ℝ) := by
      exact_mod_cast hmin
    simpa only [Int.cast_sub, Int.cast_sum, Int.cast_ite] using hR
  have hsum_eq : (∑ b : Fin 5, ((if b == a then (0 : Int) else ((Mat5.get M a b).natAbs : Int)) : ℝ)) =
      ∑ b ∈ Finset.univ.erase a, |((Mat5.get M a b : Int) : ℝ)| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    simp only [beq_self_eq_true, ↓reduceIte, Int.cast_zero, zero_add]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hne : (b == a) = false := beq_false_of_ne (Finset.mem_erase.mp hb).1
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Int.cast_natCast]
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rwa [hsum_eq] at hcast

/-- Gershgorin upper bound on a symmetric `Mat5 Nat`. -/
def gershUpper5 (U : Mat5 Nat) : Nat :=
  let row := fun a : Fin 5 => sum5 fun b => Mat5.get U a b
  max (row 0) (max (row 1) (max (row 2) (max (row 3) (row 4))))

lemma gershUpper5_ge (U : Mat5 Nat) (a : Fin 5) :
    (∑ b : Fin 5, ((Mat5.get U a b : Nat) : ℝ)) ≤ (gershUpper5 U : ℝ) := by
  have hmax : (sum5 fun b => Mat5.get U a b) ≤ gershUpper5 U := by
    unfold gershUpper5; dsimp only
    fin_cases a
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  rw [sum5_eq] at hmax
  exact_mod_cast hmax

/-- Ceiling Frobenius norm `⌈‖U‖_F⌉` on `Mat5 Nat` (pure integer `Nat.sqrt`, zero `Real.sqrt`!). -/
def frobUpper5 (U : Mat5 Nat) : Nat :=
  let s2 := sum5 fun a => sum5 fun b => Nat.mul (Mat5.get U a b) (Mat5.get U a b)
  let r := Nat.sqrt s2
  if Nat.beq (Nat.mul r r) s2 then r else Nat.add r 1

lemma frobUpper5_sq_ge (U : Mat5 Nat) :
    (∑ a : Fin 5, ∑ b : Fin 5, (((Mat5.get U a b : Nat) : ℝ)) ^ 2) ≤ ((frobUpper5 U : ℝ)) ^ 2 := by
  set s2 := sum5 fun a => sum5 fun b => Nat.mul (Mat5.get U a b) (Mat5.get U a b)
  have hnat : s2 ≤ frobUpper5 U * frobUpper5 U := by
    unfold frobUpper5; dsimp only
    change s2 ≤ (if Nat.beq (Nat.mul (Nat.sqrt s2) (Nat.sqrt s2)) s2 then Nat.sqrt s2 else Nat.add (Nat.sqrt s2) 1) * _
    split_ifs with heq
    · have h : Nat.sqrt s2 * Nat.sqrt s2 = s2 := by simpa [nat_mul_eq, Nat.beq_eq] using heq
      exact le_of_eq h.symm
    · have hlt := Nat.lt_succ_sqrt s2
      simp only [nat_add_eq]
      exact le_of_lt hlt
  have hsum_eq : (s2 : ℝ) = ∑ a : Fin 5, ∑ b : Fin 5, (((Mat5.get U a b : Nat) : ℝ)) ^ 2 := by
    dsimp only [s2]
    simp only [sum5_eq, nat_mul_eq, Nat.cast_sum, Nat.cast_mul, pow_two]
  rw [← hsum_eq, pow_two]
  exact_mod_cast hnat

/-- Tight spectral upper bound `min(Gershgorin, ⌈Frobenius⌉)` on a symmetric `Mat5 Nat`. -/
@[inline] def specBound5 (U : Mat5 Nat) : Nat :=
  Nat.min (gershUpper5 U) (frobUpper5 U)

lemma specBound5_spec {U : Mat5 Nat} (hsym : ∀ a b, Mat5.get U a b = Mat5.get U b a) (w : Fin 5 → ℝ) :
    (∑ a : Fin 5, ∑ b : Fin 5, ((Mat5.get U a b : Nat) : ℝ) * |w a| * |w b|) ≤
      (specBound5 U : ℝ) * ∑ a : Fin 5, (w a) ^ 2 := by
  unfold specBound5
  by_cases hle : gershUpper5 U ≤ frobUpper5 U
  · simp only [Nat.min_def, hle, ↓reduceIte]
    exact quad_form_gersh_upper (fun _ _ => Nat.cast_nonneg _)
      (fun a b => by exact_mod_cast hsym a b) (gershUpper5_ge U) w
  · simp only [Nat.min_def, hle, ↓reduceIte]
    exact quad_form_frob_upper (Nat.cast_nonneg _) (frobUpper5_sq_ge U) w

/-- Safe index into a 20-element SOS row. -/
@[inline] def rowGet (row : List Int) (p : Fin 20) : Int :=
  row.getD p.val 0

/-- Dot product of two integer lists. -/
def dotList : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotList as bs

lemma dotList_map (cRows : List (List Int)) (f g : List Int → Int) :
    dotList (cRows.map f) (cRows.map g) = (cRows.map fun r => f r * g r).sum := by
  induction cRows with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons, dotList, List.sum_cons, ih]

/-- Precomputed 20×20 Gram matrix `C^T C` stored as 20 rows of 20 exact `Int`s (scale `2^64`). -/
def gramMatrix (cRows : List (List Int)) : List (List Int) :=
  if cRows.isEmpty then []
  else
    let cols : List (List Int) := (List.finRange 20).map fun p => cRows.map (fun r => rowGet r p)
    cols.map fun cp => cols.map fun cq => dotList cp cq

@[inline] def gramGet (G : List (List Int)) (p q : Fin 20) : Int :=
  (G.getD p.val []).getD q.val 0

private lemma list_getD_map_finRange {α : Type} (n : Nat) (f : Fin n → α) (d : α) (p : Fin n) :
    ((List.finRange n).map f).getD p.val d = f p := by
  simp

lemma gramGet_gramMatrix (cRows : List (List Int)) (p q : Fin 20) :
    gramGet (gramMatrix cRows) p q = (cRows.map fun r => rowGet r p * rowGet r q).sum := by
  unfold gramMatrix gramGet
  cases cRows with
  | nil => simp
  | cons r rs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    set cols := (List.finRange 20).map fun k : Fin 20 => (r :: rs).map (fun row => rowGet row k)
    have hcols_len : cols.length = 20 := by simp [cols]
    have h1 : (cols.map fun cp => cols.map fun cq => dotList cp cq).getD p.val [] =
        cols.map fun cq => dotList (cols.getD p.val []) cq := by
      have hlt : p.val < (cols.map fun cp => cols.map fun cq => dotList cp cq).length := by simp [hcols_len]
      have hlt2 : p.val < cols.length := by rw [hcols_len]; exact p.isLt
      rw [List.getD_eq_getElem _ _ hlt, List.getElem_map, List.getD_eq_getElem _ _ hlt2]
    rw [h1]
    have h2 : (cols.map fun cq => dotList (cols.getD p.val []) cq).getD q.val 0 =
        dotList (cols.getD p.val []) (cols.getD q.val []) := by
      have hlt : q.val < (cols.map fun cq => dotList (cols.getD p.val []) cq).length := by simp [hcols_len]
      have hlt2 : q.val < cols.length := by rw [hcols_len]; exact q.isLt
      rw [List.getD_eq_getElem _ _ hlt, List.getElem_map, List.getD_eq_getElem _ _ hlt2]
    rw [h2]
    have hp : cols.getD p.val [] = (r :: rs).map (fun row => rowGet row p) :=
      list_getD_map_finRange 20 _ [] p
    have hq : cols.getD q.val [] = (r :: rs).map (fun row => rowGet row q) :=
      list_getD_map_finRange 20 _ [] q
    rw [hp, hq, dotList_map]

private def fin5Of20 : List (Fin 20) := [0, 1, 2, 3, 4]
private def fin15Of20 : List (Fin 20) := [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]

/-- O(1) inverse lookup of a degree-2 SOS basis index `q ∈ {5..19}` from its Kronecker slot. -/
@[inline] private def deg2IdxOfSlot (t : Nat) : Option (Fin 20) :=
  if Nat.beq t 1024 then some 5
  else if Nat.beq t 576 then some 6
  else if Nat.beq t 520 then some 7
  else if Nat.beq t 513 then some 8
  else if Nat.beq t 512 then some 9
  else if Nat.beq t 128 then some 10
  else if Nat.beq t 72  then some 11
  else if Nat.beq t 65  then some 12
  else if Nat.beq t 64  then some 13
  else if Nat.beq t 16  then some 14
  else if Nat.beq t 9   then some 15
  else if Nat.beq t 8   then some 16
  else if Nat.beq t 2   then some 17
  else if Nat.beq t 1   then some 18
  else if Nat.beq t 0   then some 19
  else none

private lemma sum_fin15_beq (bp s : Nat) (f : Fin 20 → Int) :
    (if Nat.ble bp s then
      match deg2IdxOfSlot (Nat.sub s bp) with
      | some q => f q
      | none => 0
     else 0) =
    (fin15Of20.map fun q => if Nat.beq (Nat.add bp (basisSlot q)) s then f q else 0).sum := by
  by_cases hle : bp ≤ s
  · have hble : Nat.ble bp s = true := Nat.ble_eq.mpr hle
    simp only [hble, ↓reduceIte, nat_sub_eq, nat_add_eq, Nat.beq_eq]
    have hiff : ∀ q : Fin 20, (bp + basisSlot q = s) ↔ (basisSlot q = s - bp) := fun q => by omega
    simp_rw [hiff]
    generalize s - bp = t
    by_cases h : t = 1024 ∨ t = 576 ∨ t = 520 ∨ t = 513 ∨ t = 512 ∨ t = 128 ∨ t = 72 ∨ t = 65 ∨
        t = 64 ∨ t = 16 ∨ t = 9 ∨ t = 8 ∨ t = 2 ∨ t = 1 ∨ t = 0
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [deg2IdxOfSlot, fin15Of20, basisSlot]
    · push Not at h
      rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
      simp [deg2IdxOfSlot, fin15Of20, basisSlot, Nat.beq_eq,
        h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
        Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6, Ne.symm h7,
        Ne.symm h8, Ne.symm h9, Ne.symm h10, Ne.symm h11, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h15]
  · have hble : Nat.ble bp s = false := by
      cases h : Nat.ble bp s
      · rfl
      · exact absurd (Nat.ble_eq.mp h) hle
    simp only [hble, Bool.false_eq_true, ↓reduceIte]
    symm; refine List.sum_eq_zero fun v hv => ?_
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hv
    have hne : Nat.beq (Nat.add bp (basisSlot q)) s = false := by
      cases h : Nat.beq (Nat.add bp (basisSlot q)) s
      · rfl
      · have := Nat.beq_eq.mp h; rw [nat_add_eq] at this; omega
    simp only [hne, Bool.false_eq_true, ↓reduceIte]

/-- Fast degree-`m` SOS monomial coefficient from precomputed `G = gramMatrix cRows` (scale `2^64`).
    Uses O(1) slot inverse lookup `deg2IdxOfSlot`, running in 5 ops (deg 3) and 15 ops (deg 4). -/
def sosCoeff (G : List (List Int)) (m : Nat) (s : Nat) : Int :=
  if G.isEmpty then 0
  else match m with
  | 2 =>
    fin5Of20.foldl (fun acc p =>
      fin5Of20.foldl (fun a2 q =>
        if Nat.beq (Nat.add (basisSlot p) (basisSlot q)) s then a2 + gramGet G p q else a2) acc) 0
  | 3 =>
    2 * fin5Of20.foldl (fun acc p =>
      let bp := basisSlot p
      if Nat.ble bp s then
        match deg2IdxOfSlot (Nat.sub s bp) with
        | some q => acc + gramGet G p q
        | none => acc
      else acc) 0
  | 4 =>
    fin15Of20.foldl (fun acc p =>
      let bp := basisSlot p
      if Nat.ble bp s then
        match deg2IdxOfSlot (Nat.sub s bp) with
        | some q => acc + gramGet G p q
        | none => acc
      else acc) 0
  | _ => 0

private lemma foldl_add_eq_sum {α : Type} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring

private lemma foldl_ite_add_eq_sum {α : Type} (l : List α) (cond : α → Bool) (f : α → Int) (init : Int) :
    l.foldl (fun acc x => if cond x then acc + f x else acc) init =
    init + (l.map fun x => if cond x then f x else 0).sum := by
  have hstep : ∀ (a : Int) (x : α), (if cond x then a + f x else a) = a + (if cond x then f x else 0) := by
    intro a x; cases cond x <;> simp
  simp_rw [hstep]
  exact foldl_add_eq_sum l _ init

private lemma foldl_nested_eq_sum {α β : Type} (la : List α) (lb : List β)
    (cond : α → β → Bool) (f : α → β → Int) :
    la.foldl (fun acc p => lb.foldl (fun a2 q => if cond p q then a2 + f p q else a2) acc) 0 =
    (la.map fun p => (lb.map fun q => if cond p q then f p q else 0).sum).sum := by
  have h1 : ∀ (acc : Int) (p : α),
      lb.foldl (fun a2 q => if cond p q then a2 + f p q else a2) acc =
      acc + (lb.map fun q => if cond p q then f p q else 0).sum := fun acc p =>
    foldl_ite_add_eq_sum lb (cond p) (f p) acc
  simp_rw [h1]
  rw [foldl_add_eq_sum, zero_add]

private lemma sum_fin20_split (f : Fin 20 → Int) :
    (∑ p : Fin 20, f p) = (fin5Of20.map f).sum + (fin15Of20.map f).sum := by
  have h1 : (List.finRange 20) = fin5Of20 ++ fin15Of20 := by decide
  rw [Fin.sum_univ_def, h1, List.map_append, List.sum_append]

lemma sosCoeff_eq_sum (cRows : List (List Int)) (m : Nat) (hm : m = 2 ∨ m = 3 ∨ m = 4) (s : Nat) :
    sosCoeff (gramMatrix cRows) m s =
      ∑ p : Fin 20, ∑ q : Fin 20,
        if basisDeg p + basisDeg q = m ∧ basisSlot p + basisSlot q = s then
          (cRows.map fun r => rowGet r p * rowGet r q).sum
        else 0 := by
  set G := gramMatrix cRows
  have hG : ∀ p q, gramGet G p q = (cRows.map fun r => rowGet r p * rowGet r q).sum :=
    gramGet_gramMatrix cRows
  have hGsym : ∀ p q, gramGet G p q = gramGet G q p := by
    intro p q; rw [hG, hG]
    congr 1; refine List.map_congr_left fun r _ => mul_comm _ _
  by_cases hnil : cRows = []
  · subst hnil
    have hGe : G = [] := rfl
    simp [sosCoeff, hGe]
  · have hGne : G.isEmpty = false := by
      cases cRows with
      | nil => contradiction
      | cons r rs =>
        unfold G gramMatrix; simp
    have hdeg5 : ∀ p ∈ fin5Of20, basisDeg p = 1 := by decide
    have hdeg15 : ∀ p ∈ fin15Of20, basisDeg p = 2 := by decide
    rcases hm with rfl | rfl | rfl
    · simp only [sosCoeff, hGne, Bool.false_eq_true, ↓reduceIte]
      rw [foldl_nested_eq_sum]
      rw [sum_fin20_split]
      have h15_zero : (fin15Of20.map fun p => ∑ q : Fin 20,
          if basisDeg p + basisDeg q = 2 ∧ basisSlot p + basisSlot q = s then
            (cRows.map fun r => rowGet r p * rowGet r q).sum else 0).sum = 0 := by
        refine List.sum_eq_zero fun v hv => ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
        refine Finset.sum_eq_zero fun q _ => ?_
        have hp2 := hdeg15 p hp; have hq1 := (basisDeg_bounds q).1
        have : ¬ (basisDeg p + basisDeg q = 2 ∧ basisSlot p + basisSlot q = s) := by omega
        simp [this]
      rw [h15_zero, add_zero]
      congr 1
      refine List.map_congr_left fun p hp => ?_
      rw [sum_fin20_split]
      have hq15_zero : (fin15Of20.map fun q =>
          if basisDeg p + basisDeg q = 2 ∧ basisSlot p + basisSlot q = s then
            (cRows.map fun r => rowGet r p * rowGet r q).sum else 0).sum = 0 := by
        refine List.sum_eq_zero fun v hv => ?_
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
        have hp1 := hdeg5 p hp; have hq2 := hdeg15 q hq
        have : ¬ (basisDeg p + basisDeg q = 2 ∧ basisSlot p + basisSlot q = s) := by omega
        simp [this]
      rw [hq15_zero, add_zero]
      congr 1
      refine List.map_congr_left fun q hq => ?_
      have hp1 := hdeg5 p hp; have hq1 := hdeg5 q hq
      simp only [nat_add_eq, Nat.beq_eq, hG p q, hp1, hq1, true_and]
    · simp only [sosCoeff, hGne, Bool.false_eq_true, ↓reduceIte]
      have hfold3 : (fin5Of20.foldl (fun acc p =>
            if Nat.ble (basisSlot p) s then
              match deg2IdxOfSlot (Nat.sub s (basisSlot p)) with
              | some q => acc + gramGet G p q
              | none => acc
            else acc) 0) =
          (fin5Of20.map fun p => (fin15Of20.map fun q =>
            if Nat.beq (Nat.add (basisSlot p) (basisSlot q)) s then gramGet G p q else 0).sum).sum := by
        have hstep : ∀ (acc : Int) (p : Fin 20),
            (if Nat.ble (basisSlot p) s then
              match deg2IdxOfSlot (Nat.sub s (basisSlot p)) with
              | some q => acc + gramGet G p q
              | none => acc
            else acc) =
            acc + (if Nat.ble (basisSlot p) s then
              match deg2IdxOfSlot (Nat.sub s (basisSlot p)) with
              | some q => gramGet G p q
              | none => 0
            else 0) := by
          intro acc p
          split_ifs
          · cases deg2IdxOfSlot (Nat.sub s (basisSlot p)) <;> simp
          · simp
        simp_rw [hstep, foldl_add_eq_sum, zero_add]
        congr 1; refine List.map_congr_left fun p _ => sum_fin15_beq (basisSlot p) s (gramGet G p)
      rw [hfold3]
      rw [sum_fin20_split]
      have hpart1 : (fin5Of20.map fun p => ∑ q : Fin 20,
            if basisDeg p + basisDeg q = 3 ∧ basisSlot p + basisSlot q = s then
              (cRows.map fun r => rowGet r p * rowGet r q).sum else 0).sum =
          (fin5Of20.map fun p => (fin15Of20.map fun q =>
            if Nat.beq (Nat.add (basisSlot p) (basisSlot q)) s then gramGet G p q else 0).sum).sum := by
        congr 1; refine List.map_congr_left fun p hp => ?_
        rw [sum_fin20_split]
        have hq5_zero : (fin5Of20.map fun q =>
            if basisDeg p + basisDeg q = 3 ∧ basisSlot p + basisSlot q = s then
              (cRows.map fun r => rowGet r p * rowGet r q).sum else 0).sum = 0 := by
          refine List.sum_eq_zero fun v hv => ?_
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
          have hp1 := hdeg5 p hp; have hq1 := hdeg5 q hq
          have : ¬ (basisDeg p + basisDeg q = 3 ∧ basisSlot p + basisSlot q = s) := by omega
          simp [this]
        rw [hq5_zero, zero_add]
        congr 1; refine List.map_congr_left fun q hq => ?_
        have hp1 := hdeg5 p hp; have hq2 := hdeg15 q hq
        simp only [nat_add_eq, Nat.beq_eq, hG p q, hp1, hq2, true_and]
      have hpart2 : (fin15Of20.map fun p => ∑ q : Fin 20,
            if basisDeg p + basisDeg q = 3 ∧ basisSlot p + basisSlot q = s then
              (cRows.map fun r => rowGet r p * rowGet r q).sum else 0).sum =
          (fin5Of20.map fun p => (fin15Of20.map fun q =>
            if Nat.beq (Nat.add (basisSlot p) (basisSlot q)) s then gramGet G p q else 0).sum).sum := by
        have hstep : (fin15Of20.map fun p => ∑ q : Fin 20,
              if basisDeg p + basisDeg q = 3 ∧ basisSlot p + basisSlot q = s then
                (cRows.map fun r => rowGet r p * rowGet r q).sum else 0).sum =
            (fin15Of20.map fun q => (fin5Of20.map fun p =>
              if Nat.beq (Nat.add (basisSlot p) (basisSlot q)) s then gramGet G p q else 0).sum).sum := by
          congr 1; refine List.map_congr_left fun q hq => ?_
          rw [sum_fin20_split]
          have hp15_zero : (fin15Of20.map fun p =>
              if basisDeg q + basisDeg p = 3 ∧ basisSlot q + basisSlot p = s then
                (cRows.map fun r => rowGet r q * rowGet r p).sum else 0).sum = 0 := by
            refine List.sum_eq_zero fun v hv => ?_
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
            have hq2 := hdeg15 q hq; have hp2 := hdeg15 p hp
            have : ¬ (basisDeg q + basisDeg p = 3 ∧ basisSlot q + basisSlot p = s) := by omega
            simp [this]
          rw [hp15_zero, add_zero]
          congr 1; refine List.map_congr_left fun p hp => ?_
          have hp1 := hdeg5 p hp; have hq2 := hdeg15 q hq
          rw [← hG q p, hGsym q p]
          simp only [nat_add_eq, Nat.beq_eq, hp1, hq2, true_and, add_comm (basisSlot q) (basisSlot p)]
        rw [hstep]
        have hcomm : ∀ (la : List (Fin 20)) (lb : List (Fin 20)) (F : Fin 20 → Fin 20 → Int),
            (lb.map fun q => (la.map fun p => F p q).sum).sum =
            (la.map fun p => (lb.map fun q => F p q).sum).sum := by
          intro la lb F
          induction lb with
          | nil => simp
          | cons b bs ih =>
            simp only [List.map_cons, List.sum_cons, ih]
            clear ih
            induction la with
            | nil => simp
            | cons a as iha => simp only [List.map_cons, List.sum_cons]; rw [← iha]; ring
        exact hcomm fin5Of20 fin15Of20 _
      rw [hpart1, hpart2]; ring
    · simp only [sosCoeff, hGne, Bool.false_eq_true, ↓reduceIte]
      have hfold4 : (fin15Of20.foldl (fun acc p =>
            if Nat.ble (basisSlot p) s then
              match deg2IdxOfSlot (Nat.sub s (basisSlot p)) with
              | some q => acc + gramGet G p q
              | none => acc
            else acc) 0) =
          (fin15Of20.map fun p => (fin15Of20.map fun q =>
            if Nat.beq (Nat.add (basisSlot p) (basisSlot q)) s then gramGet G p q else 0).sum).sum := by
        have hstep : ∀ (acc : Int) (p : Fin 20),
            (if Nat.ble (basisSlot p) s then
              match deg2IdxOfSlot (Nat.sub s (basisSlot p)) with
              | some q => acc + gramGet G p q
              | none => acc
            else acc) =
            acc + (if Nat.ble (basisSlot p) s then
              match deg2IdxOfSlot (Nat.sub s (basisSlot p)) with
              | some q => gramGet G p q
              | none => 0
            else 0) := by
          intro acc p
          split_ifs
          · cases deg2IdxOfSlot (Nat.sub s (basisSlot p)) <;> simp
          · simp
        simp_rw [hstep, foldl_add_eq_sum, zero_add]
        congr 1; refine List.map_congr_left fun p _ => sum_fin15_beq (basisSlot p) s (gramGet G p)
      rw [hfold4]
      rw [sum_fin20_split]
      have h5_zero : (fin5Of20.map fun p => ∑ q : Fin 20,
          if basisDeg p + basisDeg q = 4 ∧ basisSlot p + basisSlot q = s then
            (cRows.map fun r => rowGet r p * rowGet r q).sum else 0).sum = 0 := by
        refine List.sum_eq_zero fun v hv => ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
        refine Finset.sum_eq_zero fun q _ => ?_
        have hp1 := hdeg5 p hp; have hq2 := (basisDeg_bounds q).2
        have : ¬ (basisDeg p + basisDeg q = 4 ∧ basisSlot p + basisSlot q = s) := by omega
        simp [this]
      rw [h5_zero, zero_add]
      congr 1; refine List.map_congr_left fun p hp => ?_
      rw [sum_fin20_split]
      have hq5_zero : (fin5Of20.map fun q =>
          if basisDeg p + basisDeg q = 4 ∧ basisSlot p + basisSlot q = s then
            (cRows.map fun r => rowGet r p * rowGet r q).sum else 0).sum = 0 := by
        refine List.sum_eq_zero fun v hv => ?_
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
        have hp2 := hdeg15 p hp; have hq1 := hdeg5 q hq
        have : ¬ (basisDeg p + basisDeg q = 4 ∧ basisSlot p + basisSlot q = s) := by omega
        simp [this]
      rw [hq5_zero, zero_add]
      congr 1; refine List.map_congr_left fun q hq => ?_
      have hp2 := hdeg15 p hp; have hq2 := hdeg15 q hq
      simp only [nat_add_eq, Nat.beq_eq, hG p q, hp2, hq2, true_and]

/-- Exact algebraic identity: the degree-2,3,4 polynomial with coefficients `sosCoeff (gramMatrix cRows)`
    equals `∑ row ∈ cRows, (∑ p : Fin 20, row_p / 2^32 * z_p(x))^2 ≥ 0`. -/
lemma sos_poly_eq_sum_sq (cRows : List (List Int)) (x : Fin 5 → ℝ) :
    (∑ s ∈ Finset.range N_SLOTS, (sosCoeff (gramMatrix cRows) 2 s : ℝ) / S_REAL * monom 2 s x) +
    (∑ s ∈ Finset.range N_SLOTS, (sosCoeff (gramMatrix cRows) 3 s : ℝ) / S_REAL * monom 3 s x) +
    (∑ s ∈ Finset.range N_SLOTS, (sosCoeff (gramMatrix cRows) 4 s : ℝ) / S_REAL * monom 4 s x) =
    (cRows.map fun r =>
      (∑ p : Fin 20, (rowGet r p : ℝ) / S32_REAL * monom (basisDeg p) (basisSlot p) x) ^ 2).sum := by
  have hterm : ∀ (m : Nat), (m = 2 ∨ m = 3 ∨ m = 4) →
      (∑ s ∈ Finset.range N_SLOTS, (sosCoeff (gramMatrix cRows) m s : ℝ) / S_REAL * monom m s x) =
      ∑ p : Fin 20, ∑ q : Fin 20,
        if basisDeg p + basisDeg q = m then
          ((cRows.map fun r => (rowGet r p : ℝ) * (rowGet r q : ℝ)).sum) / S_REAL *
            (monom (basisDeg p) (basisSlot p) x * monom (basisDeg q) (basisSlot q) x)
        else 0 := by
    intro m hm
    have hcoeff : ∀ s, (sosCoeff (gramMatrix cRows) m s : ℝ) / S_REAL * monom m s x =
        ∑ p : Fin 20, ∑ q : Fin 20,
          if basisDeg p + basisDeg q = m ∧ basisSlot p + basisSlot q = s then
            ((cRows.map fun r => (rowGet r p : ℝ) * (rowGet r q : ℝ)).sum) / S_REAL * monom m s x
          else 0 := by
      intro s
      rw [sosCoeff_eq_sum cRows m hm s]
      simp only [Int.cast_sum, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      split_ifs with h
      · simp only [Int.cast_list_sum, List.map_map, Function.comp_def, Int.cast_mul]
      · simp
    simp_rw [hcoeff]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hdeg : basisDeg p + basisDeg q = m
    · simp only [hdeg, true_and, ↓reduceIte]
      have hp := basis_valid p; have hq := basis_valid q
      have hle7 : basisDeg p + basisDeg q ≤ 7 := by
        have := (basisDeg_bounds p).2; have := (basisDeg_bounds q).2; omega
      have hva := validSlot_add hle7 hp hq
      rw [Finset.sum_eq_single (basisSlot p + basisSlot q)]
      · simp only [↓reduceIte]
        have hmadd := monom_add hle7 hp hq x
        rw [hdeg] at hmadd; rw [hmadd]
      · intro s _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_range.mpr hva.1.1) h
    · simp [hdeg]
  rw [hterm 2 (Or.inl rfl), hterm 3 (Or.inr (Or.inl rfl)), hterm 4 (Or.inr (Or.inr rfl))]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hcombine : ∀ p : Fin 20,
      (∑ q : Fin 20, if basisDeg p + basisDeg q = 2 then
          ((cRows.map fun r => (rowGet r p : ℝ) * (rowGet r q : ℝ)).sum) / S_REAL *
            (monom (basisDeg p) (basisSlot p) x * monom (basisDeg q) (basisSlot q) x) else 0) +
      (∑ q : Fin 20, if basisDeg p + basisDeg q = 3 then
          ((cRows.map fun r => (rowGet r p : ℝ) * (rowGet r q : ℝ)).sum) / S_REAL *
            (monom (basisDeg p) (basisSlot p) x * monom (basisDeg q) (basisSlot q) x) else 0) +
      (∑ q : Fin 20, if basisDeg p + basisDeg q = 4 then
          ((cRows.map fun r => (rowGet r p : ℝ) * (rowGet r q : ℝ)).sum) / S_REAL *
            (monom (basisDeg p) (basisSlot p) x * monom (basisDeg q) (basisSlot q) x) else 0) =
      ∑ q : Fin 20, ((cRows.map fun r => (rowGet r p : ℝ) * (rowGet r q : ℝ)).sum) / S_REAL *
        (monom (basisDeg p) (basisSlot p) x * monom (basisDeg q) (basisSlot q) x) := by
    intro p
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hp := basisDeg_bounds p; have hq := basisDeg_bounds q
    have hcases : basisDeg p + basisDeg q = 2 ∨ basisDeg p + basisDeg q = 3 ∨ basisDeg p + basisDeg q = 4 := by omega
    rcases hcases with h | h | h <;> simp [h]
  simp_rw [hcombine]
  clear hterm hcombine
  induction cRows with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, add_div, add_mul, Finset.sum_add_distrib, ih]
    congr 1
    rw [pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← S32_REAL_sq]; ring

/-- O(1) lookup of `∑_{i, j : Fin 5, unitSlot i + unitSlot j = t} A2 i j`. -/
@[inline] private def quadSlotVal (A2 : Fin 5 → Fin 5 → Int) (t : Nat) : Int :=
  if Nat.beq t 1024 then A2 0 0
  else if Nat.beq t 576 then A2 0 1 + A2 1 0
  else if Nat.beq t 520 then A2 0 2 + A2 2 0
  else if Nat.beq t 513 then A2 0 3 + A2 3 0
  else if Nat.beq t 512 then A2 0 4 + A2 4 0
  else if Nat.beq t 128 then A2 1 1
  else if Nat.beq t 72  then A2 1 2 + A2 2 1
  else if Nat.beq t 65  then A2 1 3 + A2 3 1
  else if Nat.beq t 64  then A2 1 4 + A2 4 1
  else if Nat.beq t 16  then A2 2 2
  else if Nat.beq t 9   then A2 2 3 + A2 3 2
  else if Nat.beq t 8   then A2 2 4 + A2 4 2
  else if Nat.beq t 2   then A2 3 3
  else if Nat.beq t 1   then A2 3 4 + A2 4 3
  else if Nat.beq t 0   then A2 4 4
  else 0

private lemma quadSlotVal_eq (A2 : Fin 5 → Fin 5 → Int) (t : Nat) :
    quadSlotVal A2 t =
      ∑ i : Fin 5, ∑ j : Fin 5, if unitSlot i + unitSlot j = t then A2 i j else 0 := by
  by_cases h : t = 1024 ∨ t = 576 ∨ t = 520 ∨ t = 513 ∨ t = 512 ∨ t = 128 ∨ t = 72 ∨ t = 65 ∨
      t = 64 ∨ t = 16 ∨ t = 9 ∨ t = 8 ∨ t = 2 ∨ t = 1 ∨ t = 0
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp [quadSlotVal, Fin.sum_univ_five, unitSlot]; try ring)
  · push Not at h
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
    simp [quadSlotVal, Fin.sum_univ_five, unitSlot, Nat.beq_eq,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6, Ne.symm h7,
      Ne.symm h8, Ne.symm h9, Ne.symm h10, Ne.symm h11, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h15]

/-- Quadratic core subtraction `c * (x^T A2 x)` monomial coefficient at degree 2, slot `s` (scale `2^64`). -/
def quadSubCoeff (cert : LocalPosCert) (s : Nat) : Int :=
  (cert.cNum : Int) * quadSlotVal cert.A2 s

private lemma quadSubCoeff_eq_sum (cert : LocalPosCert) (s : Nat) :
    quadSubCoeff cert s =
      (cert.cNum : Int) * sum5 fun i => sum5 fun j =>
        if Nat.beq (Nat.add (unitSlot i) (unitSlot j)) s then cert.A2 i j else 0 := by
  unfold quadSubCoeff
  rw [quadSlotVal_eq]
  simp only [sum5_eq, nat_add_eq, Nat.beq_eq]

lemma quadSubCoeff_poly_eq (cert : LocalPosCert) (x : Fin 5 → ℝ) :
    (∑ s ∈ Finset.range N_SLOTS, (quadSubCoeff cert s : ℝ) / S_REAL * monom 2 s x) =
    (cert.cNum : ℝ) / S32_REAL *
      ∑ i : Fin 5, ∑ j : Fin 5, (cert.A2 i j : ℝ) / S32_REAL * x i * x j := by
  have hpt : ∀ s, (quadSubCoeff cert s : ℝ) / S_REAL * monom 2 s x =
      ∑ i : Fin 5, ∑ j : Fin 5,
        if unitSlot i + unitSlot j = s then
          ((cert.cNum : ℝ) / S32_REAL) * ((cert.A2 i j : ℝ) / S32_REAL) * monom 2 s x
        else 0 := by
    intro s
    rw [quadSubCoeff_eq_sum]
    simp only [sum5_eq, nat_add_eq, Nat.beq_eq, Int.cast_mul, Int.cast_natCast, Int.cast_sum,
      Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [← S32_REAL_sq]; ring
    · simp
  simp_rw [hpt]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hva := validSlot_add (by decide : 1 + 1 ≤ 7) (unitSlot_valid i) (unitSlot_valid j)
  rw [Finset.sum_eq_single (unitSlot i + unitSlot j)]
  · simp only [↓reduceIte]
    have hm := monom_add (by decide : 1 + 1 ≤ 7) (unitSlot_valid i) (unitSlot_valid j) x
    rw [monom_unitSlot, monom_unitSlot] at hm
    rw [hm]; ring
  · intro s _ hne; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_range.mpr hva.1.1) h

/-- Box-quartic subtraction `- (∑_k β_k x_k^2) (x^T A2 x)` coefficient at degree 4, slot `s` (scale `2^64`).
    Uses O(1) `quadSlotVal`, running in at most 5 lookups instead of 125! -/
def boxSubCoeff (cert : LocalPosCert) (betaSum : Nat) (s : Nat) : Int :=
  if Nat.beq betaSum 0 then 0
  else -(sum5Int fun k =>
    let bk := cert.beta k
    let u2 := Nat.mul 2 (unitSlot k)
    if Nat.beq bk 0 || Nat.blt s u2 then 0
    else Int.mul (bk : Int) (quadSlotVal cert.A2 (Nat.sub s u2)))

private lemma boxSubCoeff_eq_sum (cert : LocalPosCert) (betaSum s : Nat) :
    boxSubCoeff cert betaSum s =
      if Nat.beq betaSum 0 then 0
      else -(sum5 fun k =>
        (cert.beta k : Int) * sum5 fun i => sum5 fun j =>
          if Nat.beq (Nat.add (Nat.mul 2 (unitSlot k)) (Nat.add (unitSlot i) (unitSlot j))) s then cert.A2 i j else 0) := by
  unfold boxSubCoeff
  split_ifs with h0
  · rfl
  · congr 1
    rw [sum5Int_eq, sum5_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [sum5_eq, nat_add_eq, nat_mul_eq, Nat.beq_eq, Bool.or_eq_true, Nat.blt_eq]
    by_cases hbk : cert.beta k = 0
    · simp [hbk]
    · by_cases hlt : s < 2 * unitSlot k
      · simp only [hbk, hlt, or_true, ↓reduceIte]
        symm
        have hzero : (∑ i : Fin 5, ∑ j : Fin 5,
            if 2 * unitSlot k + (unitSlot i + unitSlot j) = s then cert.A2 i j else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          have : ¬ (2 * unitSlot k + (unitSlot i + unitSlot j) = s) := by omega
          simp [this]
        rw [hzero, mul_zero]
      · simp only [hbk, hlt, or_self, ↓reduceIte, nat_sub_eq]
        rw [quadSlotVal_eq]
        change (cert.beta k : Int) * _ = _
        apply congrArg ((cert.beta k : Int) * ·)
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hiff : (unitSlot i + unitSlot j = s - 2 * unitSlot k) ↔
            (2 * unitSlot k + (unitSlot i + unitSlot j) = s) := by omega
        simp [hiff]

lemma boxSubCoeff_poly_eq (cert : LocalPosCert) {betaSum : Nat}
    (hb : betaSum = sum5 cert.beta) (x : Fin 5 → ℝ) :
    (∑ s ∈ Finset.range N_SLOTS, (boxSubCoeff cert betaSum s : ℝ) / S_REAL * monom 4 s x) =
    -(∑ k : Fin 5, (cert.beta k : ℝ) / S32_REAL * (x k) ^ 2) *
      (∑ i : Fin 5, ∑ j : Fin 5, (cert.A2 i j : ℝ) / S32_REAL * x i * x j) := by
  by_cases h0 : betaSum = 0
  · have hbk : ∀ k : Fin 5, cert.beta k = 0 := by
      rw [h0, sum5_eq] at hb
      exact fun k => Nat.eq_zero_of_le_zero (by
        have := Finset.single_le_sum (f := cert.beta) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        omega)
    have hbeq : Nat.beq betaSum 0 = true := by rw [h0]; rfl
    simp [boxSubCoeff, hbeq, hbk]
  · have hbeq : Nat.beq betaSum 0 = false := by cases betaSum with | zero => contradiction | succ _ => rfl
    have hpt : ∀ s, (boxSubCoeff cert betaSum s : ℝ) / S_REAL * monom 4 s x =
        ∑ k : Fin 5, ∑ i : Fin 5, ∑ j : Fin 5,
          if unitSlot k + unitSlot k + unitSlot i + unitSlot j = s then
            -((cert.beta k : ℝ) / S32_REAL) * ((cert.A2 i j : ℝ) / S32_REAL) * monom 4 s x
          else 0 := by
      intro s
      rw [boxSubCoeff_eq_sum]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, sum5_eq, nat_add_eq, nat_mul_eq,
        Nat.beq_eq, Int.cast_neg, Int.cast_sum, Int.cast_mul, Int.cast_natCast, neg_div, neg_mul,
        Finset.mul_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have heq_slot : 2 * unitSlot k + (unitSlot i + unitSlot j) =
          unitSlot k + unitSlot k + unitSlot i + unitSlot j := by ring
      rw [heq_slot]
      split_ifs with h
      · rw [← S32_REAL_sq]; ring
      · simp
    simp_rw [hpt]
    rw [Finset.sum_comm, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm, ← neg_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hv1 := validSlot_add (by decide : 1 + 1 ≤ 7) (unitSlot_valid k) (unitSlot_valid k)
    have hv2 := validSlot_add (by decide : 2 + 1 ≤ 7) hv1.1 (unitSlot_valid i)
    have hv3 := validSlot_add (by decide : 3 + 1 ≤ 7) hv2.1 (unitSlot_valid j)
    rw [Finset.sum_eq_single (unitSlot k + unitSlot k + unitSlot i + unitSlot j)]
    · simp only [↓reduceIte]
      have hm1 := monom_add (by decide : 1 + 1 ≤ 7) (unitSlot_valid k) (unitSlot_valid k) x
      have hm2 := monom_add (by decide : 2 + 1 ≤ 7) hv1.1 (unitSlot_valid i) x
      have hm3 := monom_add (by decide : 3 + 1 ≤ 7) hv2.1 (unitSlot_valid j) x
      rw [hm3, hm2, hm1, monom_unitSlot, monom_unitSlot, monom_unitSlot]; ring
    · intro s _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_range.mpr hv3.1.1) h

/-- Combined degree-`m` subtracted polynomial coefficient (scale `2^64`). -/
@[inline] def subCoeff (cert : LocalPosCert) (G : List (List Int)) (betaSum : Nat) (m : Fin 8) (s : Nat) : Int :=
  match m.val with
  | 2 => sosCoeff G 2 s + quadSubCoeff cert s
  | 3 => sosCoeff G 3 s
  | 4 => sosCoeff G 4 s + boxSubCoeff cert betaSum s
  | _ => 0

/-- Extract signed integer midpoint `slot(pos) - slot(neg)` at degree `m`, slot `s` (scale `2^64`). -/
@[inline] def slotSigned (t : HTaylor5) (m : Fin 8) (s : Nat) : Int :=
  (slot (t.poly.pos m) s : Int) - (slot (t.poly.neg m) s : Int)

lemma slotSigned_cast (t : HTaylor5) (m : Fin 8) (s : Nat) :
    (slotSigned t m s : ℝ) / S_REAL = signedSlot t m s := by
  simp only [slotSigned, signedSlot, Int.cast_sub, Int.cast_natCast]

/-- Exact closed-form sum `∑_{β ∈ slotList d} hMult d β i j = (1 + δ_{ij}) * C(d + 6, 6)` for `d ≤ 5`. -/
@[inline] def hMultSum (d : Nat) (i j : Fin 5) : Nat :=
  let off := match d with | 0 => 1 | 1 => 7 | 2 => 28 | 3 => 84 | 4 => 210 | _ => 462
  if i == j then Nat.mul 2 off else off

private lemma hMultSum_eq : ∀ (d : Fin 6) (i j : Fin 5),
    ((slotList d.val).map fun β => hMult d.val β i j).sum = hMultSum d.val i j := by
  decide +kernel

private lemma hMultSum_symm (d : Nat) (i j : Fin 5) : hMultSum d i j = hMultSum d j i := by
  unfold hMultSum; by_cases h : i = j
  · subst h; rfl
  · have h1 : (i == j) = false := beq_false_of_ne h
    have h2 : (j == i) = false := beq_false_of_ne (Ne.symm h)
    simp [h1, h2]

/-- Fast midpoint-only whitened slice `|W^T B_β W|` using pre-unboxed `wM` and 15-entry symmetry. -/
def sliceUMid (wM : Mat5 Int) (t : HTaylor5) (cert : LocalPosCert) (G : List (List Int)) (betaSum : Nat)
    (m : Fin 8) (β : Nat) : Mat5 Nat :=
  let d := m.val - 2
  let bMid : Mat5 Int := Mat5.ofSym fun i j =>
    let s := Nat.add (Nat.add β (unitSlot i)) (unitSlot j)
    Int.mul (hMult d β i j : Int) (Int.sub (slotSigned t m s) (subCoeff cert G betaSum m s))
  let cMid : Mat5 Int := conjWTBWSym wM bMid
  Mat5.ofSym fun a b => (Mat5.get cMid a b).natAbs

lemma sliceUMid_symm (wM : Mat5 Int) (t : HTaylor5) (cert : LocalPosCert) (G : List (List Int))
    (betaSum : Nat) (m : Fin 8) (β : Nat) (a b : Fin 5) :
    Mat5.get (sliceUMid wM t cert G betaSum m β) a b =
      Mat5.get (sliceUMid wM t cert G betaSum m β) b a :=
  Mat5.ofSym_symm _ a b

/-- Build the whitened residual bound matrix `U_β` for a single degree-`(m-2)` slice `β` (scale `2^128`). -/
def sliceU (t : HTaylor5) (cert : LocalPosCert) (G : List (List Int)) (betaSum : Nat)
    (m : Fin 8) (β : Nat) : Mat5 Nat :=
  let d := m.val - 2
  let bMid : Mat5 Int := Mat5.ofSym fun i j =>
    let s := Nat.add (Nat.add β (unitSlot i)) (unitSlot j)
    (hMult d β i j : Int) * (slotSigned t m s - subCoeff cert G betaSum m s)
  let cMid : Mat5 Int := conjWTBW cert.W bMid
  let radM := t.rad.get m
  if Nat.beq radM 0 then
    Mat5.ofFn fun a b => (Mat5.get cMid a b).natAbs
  else
    let bRad : Mat5 Nat := Mat5.ofSym fun i j => Nat.mul (hMult d β i j) radM
    let cRad : Mat5 Nat := conjAbsWTBW cert.W bRad
    Mat5.ofFn fun a b => Nat.add (Mat5.get cMid a b).natAbs (Mat5.get cRad a b)

lemma sliceU_symm (t : HTaylor5) (cert : LocalPosCert) (G : List (List Int)) (betaSum : Nat)
    (m : Fin 8) (β : Nat) (a b : Fin 5) :
    Mat5.get (sliceU t cert G betaSum m β) a b = Mat5.get (sliceU t cert G betaSum m β) b a := by
  unfold sliceU; dsimp only
  set bMid : Mat5 Int := Mat5.ofSym fun i j =>
    (hMult (m.val - 2) β i j : Int) *
      (slotSigned t m (Nat.add (Nat.add β (unitSlot i)) (unitSlot j)) -
       subCoeff cert G betaSum m (Nat.add (Nat.add β (unitSlot i)) (unitSlot j)))
  have hcm := conjWTBW_symm cert.W (Mat5.ofSym_symm _) a b (B := bMid)
  split_ifs
  · simp only [Mat5.get_ofFn, hcm]
  · set bRad : Mat5 Nat := Mat5.ofSym fun i j => Nat.mul (hMult (m.val - 2) β i j) (t.rad.get m)
    have hcr := conjAbsWTBW_symm cert.W (Mat5.ofSym_symm _) a b (B := bRad)
    simp only [Mat5.get_ofFn, hcm, hcr]

/-- Fast degree-`m` accumulated whitened residual matrix `U_m` (scale `2^128`):
    factors the constant-radius term out of the `slotList` loop via `hMultSum`, skips empty
    high-degree polynomials, and uses symmetric 15-entry `conjWTBWSym` + `Mat5.addNatSym`! -/
def degU (t : HTaylor5) (cert : LocalPosCert) (G : List (List Int)) (betaSum : Nat) (m : Fin 8) : Mat5 Nat :=
  let d := m.val - 2
  let uMid :=
    if Nat.blt 4 m.val && Nat.beq (t.poly.pos m) 0 && Nat.beq (t.poly.neg m) 0 then
      Mat5.zeroNat
    else
      let wM := Mat5.ofFn cert.W
      (slotList d).foldl (fun acc β => Mat5.addNatSym acc (sliceUMid wM t cert G betaSum m β)) Mat5.zeroNat
  let radM := t.rad.get m
  if Nat.beq radM 0 then uMid
  else
    let bRadSum : Mat5 Nat := Mat5.ofSym fun i j => Nat.mul (hMultSum d i j) radM
    Mat5.addNatSym uMid (conjAbsWTBW cert.W bRadSum)

private lemma foldl_addNatSym_get (l : List Nat) (F : Nat → Mat5 Nat)
    (hF : ∀ β a b, Mat5.get (F β) a b = Mat5.get (F β) b a)
    (init : Mat5 Nat) (hi : ∀ a b, Mat5.get init a b = Mat5.get init b a) (a b : Fin 5) :
    Mat5.get (l.foldl (fun acc β => Mat5.addNatSym acc (F β)) init) a b =
    Mat5.get init a b + (l.map fun β => Mat5.get (F β) a b).sum := by
  induction l generalizing init with
  | nil => simp
  | cons β βs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (Mat5.addNatSym init (F β)) (Mat5.addNatSym_symm _ _), Mat5.get_addNatSym hi (hF β)]
    omega

lemma degU_get (t : HTaylor5) (cert : LocalPosCert) (G : List (List Int)) (betaSum : Nat)
    {m : Fin 8} (hm : 2 ≤ m.val) (a b : Fin 5) :
    Mat5.get (degU t cert G betaSum m) a b =
      ((slotList (m.val - 2)).map fun β => Mat5.get (sliceU t cert G betaSum m β) a b).sum := by
  have hd_lt : m.val - 2 < 6 := by omega
  set d := m.val - 2
  have hmid_eq : ∀ β : Nat,
      Mat5.get (sliceUMid (Mat5.ofFn cert.W) t cert G betaSum m β) a b =
        (Mat5.get (conjWTBW cert.W (Mat5.ofSym fun i j =>
          (hMult d β i j : Int) *
            (slotSigned t m (Nat.add (Nat.add β (unitSlot i)) (unitSlot j)) -
             subCoeff cert G betaSum m (Nat.add (Nat.add β (unitSlot i)) (unitSlot j))))) a b).natAbs := by
    intro β
    unfold sliceUMid; dsimp only
    set bMid : Mat5 Int := Mat5.ofSym fun i j =>
      (hMult d β i j : Int) *
        (slotSigned t m (Nat.add (Nat.add β (unitSlot i)) (unitSlot j)) -
         subCoeff cert G betaSum m (Nat.add (Nat.add β (unitSlot i)) (unitSlot j)))
    have hcm_sym : ∀ p q, (Mat5.get (conjWTBWSym (Mat5.ofFn cert.W) bMid) p q).natAbs =
        (Mat5.get (conjWTBWSym (Mat5.ofFn cert.W) bMid) q p).natAbs := fun p q => by
      rw [conjWTBWSym_get cert.W (Mat5.ofSym_symm _), conjWTBWSym_get cert.W (Mat5.ofSym_symm _),
          Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
        rw [Mat5.ofSym_symm]; ring
    change Mat5.get (Mat5.ofSym fun p q => (Mat5.get (conjWTBWSym (Mat5.ofFn cert.W) bMid) p q).natAbs) a b = _
    rw [Mat5.get_ofSym hcm_sym, conjWTBWSym_get cert.W (Mat5.ofSym_symm _), conjWTBW_get]
  have hzero_sym : ∀ p q, Mat5.get Mat5.zeroNat p q = Mat5.get Mat5.zeroNat q p :=
    fun p q => by simp [Mat5.zeroNat, Mat5.get_ofFn]
  set uMid :=
    if Nat.blt 4 m.val && Nat.beq (t.poly.pos m) 0 && Nat.beq (t.poly.neg m) 0 then
      Mat5.zeroNat
    else
      (slotList d).foldl (fun acc β => Mat5.addNatSym acc (sliceUMid (Mat5.ofFn cert.W) t cert G betaSum m β)) Mat5.zeroNat
  have huMid_sym : ∀ p q, Mat5.get uMid p q = Mat5.get uMid q p := by
    intro p q; dsimp only [uMid]
    split_ifs
    · exact hzero_sym p q
    · have hfold_sym : ∀ (l : List Nat) (init : Mat5 Nat),
          (∀ x y, Mat5.get init x y = Mat5.get init y x) →
          Mat5.get (l.foldl (fun acc β => Mat5.addNatSym acc (sliceUMid (Mat5.ofFn cert.W) t cert G betaSum m β)) init) p q =
          Mat5.get (l.foldl (fun acc β => Mat5.addNatSym acc (sliceUMid (Mat5.ofFn cert.W) t cert G betaSum m β)) init) q p := by
        intro l; induction l with
        | nil => intro init hi; exact hi p q
        | cons β βs ih => intro init _; exact ih _ (Mat5.addNatSym_symm _ _)
      exact hfold_sym (slotList d) Mat5.zeroNat hzero_sym
  have huMid_get : Mat5.get uMid a b =
      ((slotList d).map fun β =>
        (Mat5.get (conjWTBW cert.W (Mat5.ofSym fun i j =>
          (hMult d β i j : Int) *
            (slotSigned t m (Nat.add (Nat.add β (unitSlot i)) (unitSlot j)) -
             subCoeff cert G betaSum m (Nat.add (Nat.add β (unitSlot i)) (unitSlot j))))) a b).natAbs).sum := by
    dsimp only [uMid]
    split_ifs with hz
    · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hz
      obtain ⟨⟨hm4, hp0⟩, hn0⟩ := hz
      rw [Mat5.zeroNat, Mat5.get_ofFn]
      symm; refine List.sum_eq_zero fun v hv => ?_
      obtain ⟨β, _, rfl⟩ := List.mem_map.mp hv
      rw [conjWTBW_get]
      have hsub0 : ∀ s, subCoeff cert G betaSum m s = 0 := by
        intro s; fin_cases m <;> dsimp only at hm4 ⊢ <;> first | omega | rfl
      have hss0 : ∀ s, slotSigned t m s = 0 := by
        intro s; simp [slotSigned, hp0, hn0, slot_zero]
      have hsum0 : (∑ i : Fin 5, ∑ j : Fin 5,
          cert.W i a * Mat5.get (Mat5.ofSym fun i j =>
            (hMult d β i j : Int) *
              (slotSigned t m (Nat.add (Nat.add β (unitSlot i)) (unitSlot j)) -
               subCoeff cert G betaSum m (Nat.add (Nat.add β (unitSlot i)) (unitSlot j)))) i j *
          cert.W j b) = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        have hbz : Mat5.get (Mat5.ofSym fun i j =>
            (hMult d β i j : Int) *
              (slotSigned t m (Nat.add (Nat.add β (unitSlot i)) (unitSlot j)) -
               subCoeff cert G betaSum m (Nat.add (Nat.add β (unitSlot i)) (unitSlot j)))) i j = 0 := by
          rw [Mat5.get_ofSym (fun p q => by simp [hss0, hsub0])]
          simp [hss0, hsub0]
        rw [hbz]; ring
      rw [hsum0]; rfl
    · rw [foldl_addNatSym_get _ _ (sliceUMid_symm _ _ _ _ _ _) _ hzero_sym]
      simp only [Mat5.zeroNat, Mat5.get_ofFn, zero_add]
      congr 1; refine List.map_congr_left fun β _ => hmid_eq β
  unfold degU; dsimp only
  change Mat5.get (if Nat.beq (t.rad.get m) 0 then uMid
    else Mat5.addNatSym uMid (conjAbsWTBW cert.W (Mat5.ofSym fun i j => Nat.mul (hMultSum d i j) (t.rad.get m)))) a b = _
  by_cases hrad0 : t.rad.get m = 0
  · have hbeq : Nat.beq (t.rad.get m) 0 = true := by rw [hrad0]; rfl
    simp only [hbeq, ↓reduceIte]
    rw [huMid_get]
    congr 1; refine List.map_congr_left fun β _ => ?_
    unfold sliceU; dsimp only; rw [hbeq]; simp only [↓reduceIte, Mat5.get_ofFn]; rfl
  · have hbeq : Nat.beq (t.rad.get m) 0 = false := by cases h : t.rad.get m with | zero => contradiction | succ _ => rfl
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    rw [Mat5.get_addNatSym huMid_sym (conjAbsWTBW_symm cert.W (Mat5.ofSym_symm _)), huMid_get]
    have hrad_sum : Mat5.get (conjAbsWTBW cert.W (Mat5.ofSym fun i j => Nat.mul (hMultSum d i j) (t.rad.get m))) a b =
        ((slotList d).map fun β =>
          Mat5.get (conjAbsWTBW cert.W (Mat5.ofSym fun i j => Nat.mul (hMult d β i j) (t.rad.get m))) a b).sum := by
      have hcomm : ∀ (l : List Nat) (F : Nat → Fin 5 → Fin 5 → Nat),
          (l.map fun β => ∑ i : Fin 5, ∑ j : Fin 5, F β i j).sum =
          ∑ i : Fin 5, ∑ j : Fin 5, (l.map fun β => F β i j).sum := by
        intro l F; induction l with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib]
      have hmul_const : ∀ (l : List Nat) (g : Nat → Nat) (c : Nat),
          (l.map fun β => c * g β).sum = c * (l.map g).sum := by
        intro l g c; induction l with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
      have hmul_right : ∀ (l : List Nat) (g : Nat → Nat) (c : Nat),
          (l.map fun β => g β * c).sum = (l.map g).sum * c := by
        intro l g c; induction l with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]
      rw [conjAbsWTBW_get]
      simp_rw [conjAbsWTBW_get]
      rw [hcomm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Mat5.get_ofSym (fun p q => by rw [hMultSum_symm])]
      have hsym_β : ∀ β, Mat5.get (Mat5.ofSym fun p q => Nat.mul (hMult d β p q) (t.rad.get m)) i j =
          hMult d β i j * t.rad.get m := fun β => by
        rw [Mat5.get_ofSym (fun p q => by rw [hMult_symm]), nat_mul_eq]
      simp_rw [hsym_β, nat_mul_eq]
      rw [hmul_right (slotList d) (fun β => (cert.W i a).natAbs * (hMult d β i j * t.rad.get m)) (cert.W j b).natAbs,
          hmul_const (slotList d) (fun β => hMult d β i j * t.rad.get m) (cert.W i a).natAbs,
          hmul_right (slotList d) (fun β => hMult d β i j) (t.rad.get m)]
      have hhs := hMultSum_eq ⟨d, hd_lt⟩ i j
      rw [hhs]
    rw [hrad_sum]
    have hlist_add : ∀ (l : List Nat) (f g : Nat → Nat),
        (l.map f).sum + (l.map g).sum = (l.map fun β => f β + g β).sum := by
      intro l f g; induction l with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons]; omega
    rw [hlist_add]
    congr 1; refine List.map_congr_left fun β _ => ?_
    unfold sliceU; dsimp only; rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte, Mat5.get_ofFn, nat_add_eq]; rfl

lemma degU_symm (t : HTaylor5) (cert : LocalPosCert) (G : List (List Int)) (betaSum : Nat)
    {m : Fin 8} (hm : 2 ≤ m.val) (a b : Fin 5) :
    Mat5.get (degU t cert G betaSum m) a b = Mat5.get (degU t cert G betaSum m) b a := by
  rw [degU_get t cert G betaSum hm, degU_get t cert G betaSum hm]
  congr 1; refine List.map_congr_left fun β _ => sliceU_symm t cert G betaSum m β a b

/-- Degree-`m` perturbation bound `eps_m` in scale `2^128` (`m ∈ {2..7}`). -/
def degEps (t : HTaylor5) (cert : LocalPosCert) (G : List (List Int)) (betaSum : Nat) (m : Fin 8) : Nat :=
  let u := degU t cert G betaSum m
  let sb := specBound5 u
  let rp := rPowS t.r (m.val - 2)
  let denom := Nat.mul (Nat.mul m.val (Nat.sub m.val 1)) SCALE
  divCeil (Nat.mul sb rp) denom

/-- Check that a 5×5 `Int` function is symmetric. -/
def isSym5 (A : Fin 5 → Fin 5 → Int) : Bool :=
  (List.finRange 5).all fun i => (List.finRange 5).all fun j => A i j == A j i

lemma isSym5_iff {A : Fin 5 → Fin 5 → Int} :
    isSym5 A = true ↔ ∀ i j : Fin 5, A i j = A j i := by
  simp only [isSym5, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]

/-- Decidable pure-kernel 20×20 weighted-box SOS + Gershgorin/Frobenius local positivity verifier!
    When `checkLocalPos5 t cert = true` (and `f` vanishes to 1st order at `0`),
    `f(x) > 0` for all `x ∈ [-r, r]^5 \ {0}`! -/
def checkLocalPos5 (t : HTaylor5) (cert : LocalPosCert) : Bool :=
  if !t.ok then false
  else if !isSym5 cert.A2 then false
  else
    let betaSum := sum5 cert.beta
    let drop := shiftCeilS (Nat.mul (rPowS t.r 2) betaSum)
    if !Nat.blt drop cert.cNum then false
    else
      let cEff := Nat.sub cert.cNum drop
      let coreA : Mat5 Int := Mat5.ofSym fun i j => (cEff : Int) * cert.A2 i j
      let m0 : Mat5 Int := conjWTBW cert.W coreA
      let lmin : Int := gershLower5 m0
      if lmin ≤ 0 then false
      else
        let G := gramMatrix cert.cRows
        let e2 := degEps t cert G betaSum 2
        let e3 := degEps t cert G betaSum 3
        let e4 := degEps t cert G betaSum 4
        let e5 := degEps t cert G betaSum 5
        let e6 := degEps t cert G betaSum 6
        let e7 := degEps t cert G betaSum 7
        let gw : Mat5 Nat := Mat5.ofSym fun a b => (sum5 fun i => cert.W i a * cert.W i b).natAbs
        let wNormSq := specBound5 gw
        let eRem := shiftCeilS (Nat.mul (Nat.mul t.R (rPowS t.r 6)) wNormSq)
        let eTot := Nat.add e2 (Nat.add e3 (Nat.add e4 (Nat.add e5 (Nat.add e6 (Nat.add e7 eRem)))))
        decide ((eTot : Int) < lmin)

private lemma sliceU_bound {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    {a : Fin 8 → Nat → ℝ} (hs : SoundWith t r_real f a)
    (cert : LocalPosCert) (G : List (List Int)) (betaSum : Nat)
    {m : Fin 8} (hm : 2 ≤ m.val) {β : Nat} (hβ : validSlot (m.val - 2) β)
    (w : Fin 5 → ℝ) :
    let x : Fin 5 → ℝ := fun i => ∑ k : Fin 5, (cert.W i k : ℝ) / S32_REAL * w k
    |∑ i : Fin 5, ∑ j : Fin 5,
      (hMult (m.val - 2) β i j : ℝ) *
      (a m (β + unitSlot i + unitSlot j) - (subCoeff cert G betaSum m (β + unitSlot i + unitSlot j) : ℝ) / S_REAL) *
      x i * x j| ≤
    (∑ p : Fin 5, ∑ q : Fin 5, ((Mat5.get (sliceU t cert G betaSum m β) p q : Nat) : ℝ) * |w p| * |w q|) /
      (S_REAL * S_REAL) := by
  intro x
  set d := m.val - 2
  have hdm : d + 2 = m.val := by omega
  set cMidFun : Fin 5 → Fin 5 → Int := fun i j =>
    let s := Nat.add (Nat.add β (unitSlot i)) (unitSlot j)
    (hMult d β i j : Int) * (slotSigned t m s - subCoeff cert G betaSum m s)
  have hcMid_sym : ∀ i j, cMidFun i j = cMidFun j i := by
    intro i j
    simp only [cMidFun, nat_add_eq, hMult_symm d β i j, add_assoc, add_comm (unitSlot i) (unitSlot j)]
  set bMid : Mat5 Int := Mat5.ofSym cMidFun
  set cMid : Mat5 Int := conjWTBW cert.W bMid
  have hδ : ∀ i j : Fin 5,
      |a m (β + unitSlot i + unitSlot j) - signedSlot t m (β + unitSlot i + unitSlot j)| ≤
      (t.rad.get m : ℝ) / S_REAL := by
    intro i j
    have hv := (expOf_step2 (by omega : d + 2 ≤ 7) hβ i j 0).1
    rw [hdm] at hv
    exact hs.coeff_bound m _ hv
  have hsplit : (∑ i : Fin 5, ∑ j : Fin 5,
        (hMult d β i j : ℝ) *
        (a m (β + unitSlot i + unitSlot j) - (subCoeff cert G betaSum m (β + unitSlot i + unitSlot j) : ℝ) / S_REAL) *
        x i * x j) =
      (∑ p : Fin 5, ∑ q : Fin 5, ((Mat5.get cMid p q : Int) : ℝ) / (S_REAL * S_REAL) * w p * w q) +
      (∑ i : Fin 5, ∑ j : Fin 5,
        (hMult d β i j : ℝ) *
        (a m (β + unitSlot i + unitSlot j) - signedSlot t m (β + unitSlot i + unitSlot j)) *
        x i * x j) := by
    have hmid_eq : (∑ p : Fin 5, ∑ q : Fin 5, ((Mat5.get cMid p q : Int) : ℝ) / (S_REAL * S_REAL) * w p * w q) =
        ∑ i : Fin 5, ∑ j : Fin 5,
          (hMult d β i j : ℝ) *
          (signedSlot t m (β + unitSlot i + unitSlot j) -
            (subCoeff cert G betaSum m (β + unitSlot i + unitSlot j) : ℝ) / S_REAL) *
          x i * x j := by
      have h1 : ∀ p q : Fin 5, ((Mat5.get cMid p q : Int) : ℝ) / (S_REAL * S_REAL) * w p * w q =
          ∑ i : Fin 5, ∑ j : Fin 5,
            (hMult d β i j : ℝ) *
            (signedSlot t m (β + unitSlot i + unitSlot j) -
              (subCoeff cert G betaSum m (β + unitSlot i + unitSlot j) : ℝ) / S_REAL) *
            ((cert.W i p : ℝ) / S32_REAL * w p) * ((cert.W j q : ℝ) / S32_REAL * w q) := by
        intro p q
        rw [conjWTBW_get]
        simp only [Int.cast_sum, Int.cast_mul, Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Mat5.get_ofSym hcMid_sym]
        simp only [cMidFun, nat_add_eq, Int.cast_mul, Int.cast_natCast, Int.cast_sub]
        rw [← slotSigned_cast, ← S32_REAL_sq]
        have hS : S32_REAL ≠ 0 := ne_of_gt S32_REAL_pos
        field_simp [hS]
      simp_rw [h1]
      have hsw1 : (∑ p : Fin 5, ∑ q : Fin 5, ∑ i : Fin 5, ∑ j : Fin 5,
            (hMult d β i j : ℝ) *
            (signedSlot t m (β + unitSlot i + unitSlot j) -
              (subCoeff cert G betaSum m (β + unitSlot i + unitSlot j) : ℝ) / S_REAL) *
            ((cert.W i p : ℝ) / S32_REAL * w p) * ((cert.W j q : ℝ) / S32_REAL * w q)) =
          ∑ i : Fin 5, ∑ j : Fin 5, ∑ p : Fin 5, ∑ q : Fin 5,
            (hMult d β i j : ℝ) *
            (signedSlot t m (β + unitSlot i + unitSlot j) -
              (subCoeff cert G betaSum m (β + unitSlot i + unitSlot j) : ℝ) / S_REAL) *
            ((cert.W i p : ℝ) / S32_REAL * w p) * ((cert.W j q : ℝ) / S32_REAL * w q) := by
        have step1 : ∀ p : Fin 5, (∑ q : Fin 5, ∑ i : Fin 5, ∑ j : Fin 5,
              (hMult d β i j : ℝ) *
              (signedSlot t m (β + unitSlot i + unitSlot j) -
                (subCoeff cert G betaSum m (β + unitSlot i + unitSlot j) : ℝ) / S_REAL) *
              ((cert.W i p : ℝ) / S32_REAL * w p) * ((cert.W j q : ℝ) / S32_REAL * w q)) =
            ∑ i : Fin 5, ∑ j : Fin 5, ∑ q : Fin 5,
              (hMult d β i j : ℝ) *
              (signedSlot t m (β + unitSlot i + unitSlot j) -
                (subCoeff cert G betaSum m (β + unitSlot i + unitSlot j) : ℝ) / S_REAL) *
              ((cert.W i p : ℝ) / S32_REAL * w p) * ((cert.W j q : ℝ) / S32_REAL * w q) := by
          intro p
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        simp_rw [step1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      rw [hsw1]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hmid_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit]
  have hmid_abs : |∑ p : Fin 5, ∑ q : Fin 5, ((Mat5.get cMid p q : Int) : ℝ) / (S_REAL * S_REAL) * w p * w q| ≤
      (∑ p : Fin 5, ∑ q : Fin 5, ((Mat5.get cMid p q).natAbs : ℝ) * |w p| * |w q|) / (S_REAL * S_REAL) := by
    rw [Finset.sum_div]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
    rw [Finset.sum_div]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun q _ => ?_)
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (mul_pos S_REAL_pos S_REAL_pos), ← Int.cast_abs,
      Int.abs_eq_natAbs, Int.cast_natCast]
    ring_nf; exact le_refl _
  by_cases hrad0 : t.rad.get m = 0
  · have hrad_zero : (∑ i : Fin 5, ∑ j : Fin 5,
        (hMult d β i j : ℝ) *
        (a m (β + unitSlot i + unitSlot j) - signedSlot t m (β + unitSlot i + unitSlot j)) *
        x i * x j) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have h0 := hδ i j
      rw [hrad0, Nat.cast_zero, zero_div] at h0
      rw [abs_nonpos_iff.mp h0]; ring
    rw [hrad_zero, add_zero]
    have hbeq : Nat.beq (t.rad.get m) 0 = true := by rw [hrad0]; rfl
    have hsu : ∀ p q, Mat5.get (sliceU t cert G betaSum m β) p q = (Mat5.get cMid p q).natAbs := by
      intro p q
      unfold sliceU; dsimp only; rw [hbeq]; simp only [↓reduceIte, Mat5.get_ofFn]; rfl
    simp_rw [hsu]; exact hmid_abs
  · have hbeq : Nat.beq (t.rad.get m) 0 = false := by cases h : t.rad.get m with | zero => contradiction | succ _ => rfl
    set bRad : Mat5 Nat := Mat5.ofSym fun i j => Nat.mul (hMult d β i j) (t.rad.get m)
    set cRad : Mat5 Nat := conjAbsWTBW cert.W bRad
    have hbRad_sym : ∀ i j, Nat.mul (hMult d β i j) (t.rad.get m) = Nat.mul (hMult d β j i) (t.rad.get m) :=
      fun i j => by rw [hMult_symm]
    have hrad_abs : |∑ i : Fin 5, ∑ j : Fin 5,
          (hMult d β i j : ℝ) *
          (a m (β + unitSlot i + unitSlot j) - signedSlot t m (β + unitSlot i + unitSlot j)) *
          x i * x j| ≤
        (∑ p : Fin 5, ∑ q : Fin 5, ((Mat5.get cRad p q : Nat) : ℝ) * |w p| * |w q|) / (S_REAL * S_REAL) := by
      have hx_abs : ∀ i : Fin 5, |x i| ≤ ∑ p : Fin 5, ((cert.W i p).natAbs : ℝ) / S32_REAL * |w p| := by
        intro i
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
        rw [abs_mul, abs_div, abs_of_pos S32_REAL_pos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hterm_le : |∑ i : Fin 5, ∑ j : Fin 5,
            (hMult d β i j : ℝ) *
            (a m (β + unitSlot i + unitSlot j) - signedSlot t m (β + unitSlot i + unitSlot j)) *
            x i * x j| ≤
          ∑ i : Fin 5, ∑ j : Fin 5,
            (hMult d β i j : ℝ) * ((t.rad.get m : ℝ) / S_REAL) *
            (∑ p : Fin 5, ((cert.W i p).natAbs : ℝ) / S32_REAL * |w p|) *
            (∑ q : Fin 5, ((cert.W j q).natAbs : ℝ) / S32_REAL * |w q|) := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have h1 : (hMult d β i j : ℝ) * |a m (β + unitSlot i + unitSlot j) - signedSlot t m (β + unitSlot i + unitSlot j)| ≤
            (hMult d β i j : ℝ) * ((t.rad.get m : ℝ) / S_REAL) :=
          mul_le_mul_of_nonneg_left (hδ i j) (Nat.cast_nonneg _)
        have h2 : (hMult d β i j : ℝ) * |a m (β + unitSlot i + unitSlot j) - signedSlot t m (β + unitSlot i + unitSlot j)| * |x i| ≤
            (hMult d β i j : ℝ) * ((t.rad.get m : ℝ) / S_REAL) *
            (∑ p : Fin 5, ((cert.W i p).natAbs : ℝ) / S32_REAL * |w p|) :=
          mul_le_mul h1 (hx_abs i) (abs_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le))
        exact mul_le_mul h2 (hx_abs j) (abs_nonneg _)
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le))
            (Finset.sum_nonneg fun _ _ => mul_nonneg (div_nonneg (Nat.cast_nonneg _) S32_REAL_pos.le) (abs_nonneg _)))
      refine le_trans hterm_le (le_of_eq ?_)
      have hcrad_eq : (∑ p : Fin 5, ∑ q : Fin 5, ((Mat5.get cRad p q : Nat) : ℝ) * |w p| * |w q|) / (S_REAL * S_REAL) =
          ∑ p : Fin 5, ∑ q : Fin 5, ∑ i : Fin 5, ∑ j : Fin 5,
            (hMult d β i j : ℝ) * ((t.rad.get m : ℝ) / S_REAL) *
            (((cert.W i p).natAbs : ℝ) / S32_REAL * |w p|) *
            (((cert.W j q).natAbs : ℝ) / S32_REAL * |w q|) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [conjAbsWTBW_get]
        simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Mat5.get_ofSym hbRad_sym]
        simp only [nat_mul_eq, Nat.cast_mul, ← S32_REAL_sq]
        have hS : S32_REAL ≠ 0 := ne_of_gt S32_REAL_pos
        field_simp [hS]
      rw [hcrad_eq]
      symm
      have hsw : ∀ p : Fin 5, (∑ q : Fin 5, ∑ i : Fin 5, ∑ j : Fin 5,
            (hMult d β i j : ℝ) * ((t.rad.get m : ℝ) / S_REAL) *
            (((cert.W i p).natAbs : ℝ) / S32_REAL * |w p|) *
            (((cert.W j q).natAbs : ℝ) / S32_REAL * |w q|)) =
          ∑ i : Fin 5, ∑ j : Fin 5, ∑ q : Fin 5,
            (hMult d β i j : ℝ) * ((t.rad.get m : ℝ) / S_REAL) *
            (((cert.W i p).natAbs : ℝ) / S32_REAL * |w p|) *
            (((cert.W j q).natAbs : ℝ) / S32_REAL * |w q|) := by
        intro p; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      simp_rw [hsw]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hsu : ∀ p q, ((Mat5.get (sliceU t cert G betaSum m β) p q : Nat) : ℝ) =
        ((Mat5.get cMid p q).natAbs : ℝ) + ((Mat5.get cRad p q : Nat) : ℝ) := by
      intro p q
      have hnat : Mat5.get (sliceU t cert G betaSum m β) p q =
          (Mat5.get cMid p q).natAbs + Mat5.get cRad p q := by
        unfold sliceU; dsimp only; rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte, Mat5.get_ofFn, nat_add_eq]; rfl
      rw [hnat, Nat.cast_add]
    have hsum_split : (∑ p : Fin 5, ∑ q : Fin 5, ((Mat5.get (sliceU t cert G betaSum m β) p q : Nat) : ℝ) * |w p| * |w q|) /
          (S_REAL * S_REAL) =
        (∑ p : Fin 5, ∑ q : Fin 5, ((Mat5.get cMid p q).natAbs : ℝ) * |w p| * |w q|) / (S_REAL * S_REAL) +
        (∑ p : Fin 5, ∑ q : Fin 5, ((Mat5.get cRad p q : Nat) : ℝ) * |w p| * |w q|) / (S_REAL * S_REAL) := by
      rw [← add_div, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => by rw [hsu p q]; ring
    rw [hsum_split]
    exact le_trans (abs_add_le _ _) (add_le_add hmid_abs hrad_abs)

private lemma sosCoeff_eq_zero_of_not_valid (cRows : List (List Int)) {m s : Nat}
    (hm : m = 2 ∨ m = 3 ∨ m = 4) (hnv : ¬ validSlot m s) :
    sosCoeff (gramMatrix cRows) m s = 0 := by
  rw [sosCoeff_eq_sum cRows m hm s]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  split_ifs with h
  · exfalso
    have hle7 : basisDeg p + basisDeg q ≤ 7 := by
      have := (basisDeg_bounds p).2; have := (basisDeg_bounds q).2; omega
    have hv := (validSlot_add hle7 (basis_valid p) (basis_valid q)).1
    rw [h.1, h.2] at hv
    exact hnv hv
  · rfl

private lemma quadSubCoeff_eq_zero_of_not_valid (cert : LocalPosCert) {s : Nat}
    (hnv : ¬ validSlot 2 s) : quadSubCoeff cert s = 0 := by
  rw [quadSubCoeff_eq_sum]
  have h0 : (sum5 fun i => sum5 fun j =>
      if Nat.beq (Nat.add (unitSlot i) (unitSlot j)) s then cert.A2 i j else 0) = 0 := by
    simp only [sum5_eq, nat_add_eq, Nat.beq_eq]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · exfalso
      have hv := (validSlot_add (by decide : 1 + 1 ≤ 7) (unitSlot_valid i) (unitSlot_valid j)).1
      rw [h] at hv; exact hnv hv
    · rfl
  rw [h0, mul_zero]

private lemma boxSubCoeff_eq_zero_of_not_valid (cert : LocalPosCert) (betaSum : Nat) {s : Nat}
    (hnv : ¬ validSlot 4 s) : boxSubCoeff cert betaSum s = 0 := by
  rw [boxSubCoeff_eq_sum]
  split_ifs
  · rfl
  · have h0 : (sum5 fun k => (cert.beta k : Int) * sum5 fun i => sum5 fun j =>
        if Nat.beq (Nat.add (Nat.mul 2 (unitSlot k)) (Nat.add (unitSlot i) (unitSlot j))) s then cert.A2 i j else 0) = 0 := by
      simp only [sum5_eq, nat_add_eq, nat_mul_eq, Nat.beq_eq]
      refine Finset.sum_eq_zero fun k _ => ?_
      have h1 : (∑ i : Fin 5, ∑ j : Fin 5,
          if 2 * unitSlot k + (unitSlot i + unitSlot j) = s then cert.A2 i j else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        split_ifs with h
        · exfalso
          have hv1 := (validSlot_add (by decide : 1 + 1 ≤ 7) (unitSlot_valid k) (unitSlot_valid k)).1
          have hv2 := (validSlot_add (by decide : 2 + 1 ≤ 7) hv1 (unitSlot_valid i)).1
          have hv3 := (validSlot_add (by decide : 3 + 1 ≤ 7) hv2 (unitSlot_valid j)).1
          have hseq : unitSlot k + unitSlot k + unitSlot i + unitSlot j = s := by omega
          rw [hseq] at hv3; exact hnv hv3
        · rfl
      rw [h1, mul_zero]
    rw [h0, neg_zero]

private lemma subCoeff_eq_zero_of_not_valid (cert : LocalPosCert) (betaSum : Nat) {m : Fin 8} {s : Nat}
    (hnv : ¬ validSlot m.val s) : subCoeff cert (gramMatrix cert.cRows) betaSum m s = 0 := by
  fin_cases m
  · rfl
  · rfl
  · change sosCoeff (gramMatrix cert.cRows) 2 s + quadSubCoeff cert s = 0
    rw [sosCoeff_eq_zero_of_not_valid _ (Or.inl rfl) hnv, quadSubCoeff_eq_zero_of_not_valid _ hnv, add_zero]
  · change sosCoeff (gramMatrix cert.cRows) 3 s = 0
    exact sosCoeff_eq_zero_of_not_valid _ (Or.inr (Or.inl rfl)) hnv
  · change sosCoeff (gramMatrix cert.cRows) 4 s + boxSubCoeff cert betaSum s = 0
    rw [sosCoeff_eq_zero_of_not_valid _ (Or.inr (Or.inr rfl)) hnv, boxSubCoeff_eq_zero_of_not_valid _ _ hnv, add_zero]
  · rfl
  · rfl
  · rfl

private lemma list_abs_sum_le {α : Type} (l : List α) (f : α → ℝ) :
    |(l.map f).sum| ≤ (l.map fun x => |f x|).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact le_trans (abs_add_le _ _) (add_le_add (le_refl _) ih)

private lemma list_map_sum_le {α : Type} (l : List α) (f g : α → ℝ) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (List.mem_cons_self ..)) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

private lemma list_sum_mul_const {α : Type} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]

private lemma list_map_div_sum {α : Type} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun x => f x / c).sum = (l.map f).sum / c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, add_div]

private lemma list_sum_fin5_comm {α : Type} (l : List α) (F : α → Fin 5 → Fin 5 → ℝ) :
    (l.map fun β => ∑ p : Fin 5, ∑ q : Fin 5, F β p q).sum =
    ∑ p : Fin 5, ∑ q : Fin 5, (l.map fun β => F β p q).sum := by
  induction l with
  | nil => simp
  | cons β βs ih =>
    simp only [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib]

private lemma degEps_bound {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    {a : Fin 8 → Nat → ℝ} (hs : SoundWith t r_real f a)
    (cert : LocalPosCert) (betaSum : Nat)
    {m : Fin 8} (hm : 2 ≤ m.val)
    {w : Fin 5 → ℝ}
    (hx_bd : ∀ i : Fin 5, |∑ k : Fin 5, (cert.W i k : ℝ) / S32_REAL * w k| ≤ r_real) :
    let G := gramMatrix cert.cRows
    let x : Fin 5 → ℝ := fun i => ∑ k : Fin 5, (cert.W i k : ℝ) / S32_REAL * w k
    |∑ s ∈ Finset.range N_SLOTS,
      (a m s - (subCoeff cert G betaSum m s : ℝ) / S_REAL) * monom m.val s x| ≤
    (degEps t cert G betaSum m : ℝ) / (S_REAL * S_REAL) * ∑ p : Fin 5, (w p) ^ 2 := by
  intro G x
  set d := m.val - 2
  have hdm : d + 2 = m.val := by omega
  set c : Nat → ℝ := fun s => a m s - (subCoeff cert G betaSum m s : ℝ) / S_REAL
  have hc_supp : ∀ s, ¬ validSlot m.val s → c s = 0 := by
    intro s hnv
    dsimp only [c, G]
    rw [hs.a_supp m s hnv, subCoeff_eq_zero_of_not_valid cert betaSum hnv]
    simp
  have heuler := euler_decomp hm hc_supp x
  have hfac_pos_nat : 0 < m.val * (m.val - 1) := Nat.mul_pos (by omega) (by omega)
  have hfac_pos : (0 : ℝ) < ((m.val * (m.val - 1) : Nat) : ℝ) := Nat.cast_pos.mpr hfac_pos_nat
  have hnx : normInf x ≤ r_real := normInf_le_iff.mpr hx_bd
  have hrp_bd : r_real ^ d ≤ (rPowS t.r d : ℝ) / S_REAL := rPowS_spec hs.r_nonneg hs.r_bound d
  have habs_euler : ((m.val * (m.val - 1) : Nat) : ℝ) *
        |∑ s ∈ Finset.range N_SLOTS, c s * monom m.val s x| ≤
      ((rPowS t.r d : ℝ) / S_REAL) *
      ((∑ p : Fin 5, ∑ q : Fin 5, ((Mat5.get (degU t cert G betaSum m) p q : Nat) : ℝ) * |w p| * |w q|) /
        (S_REAL * S_REAL)) := by
    rw [← abs_of_pos hfac_pos, ← abs_mul, heuler]
    refine le_trans (list_abs_sum_le _ _) ?_
    have hpt : ∀ β ∈ slotList d,
        |monom d β x * ∑ i : Fin 5, ∑ j : Fin 5, (hMult d β i j : ℝ) * c (β + unitSlot i + unitSlot j) * x i * x j| ≤
        ((rPowS t.r d : ℝ) / S_REAL) *
        ((∑ p : Fin 5, ∑ q : Fin 5, ((Mat5.get (sliceU t cert G betaSum m β) p q : Nat) : ℝ) * |w p| * |w q|) /
          (S_REAL * S_REAL)) := by
      intro β hβm
      have hβ : validSlot d β := (mem_slotList_iff (by omega)).mp hβm
      rw [abs_mul]
      have hmon : |monom d β x| ≤ (rPowS t.r d : ℝ) / S_REAL :=
        le_trans (abs_monom_le hβ x) (le_trans (pow_le_pow_left₀ (normInf_nonneg x) hnx d) hrp_bd)
      have hslice := sliceU_bound hs cert G betaSum hm hβ w
      exact mul_le_mul hmon hslice (abs_nonneg _) (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le)
    refine le_trans (list_map_sum_le _ _ _ hpt) ?_
    rw [list_sum_mul_const]
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le)
    rw [list_map_div_sum]
    apply congrArg (· / (S_REAL * S_REAL))
    rw [list_sum_fin5_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [degU_get t cert G betaSum hm, Nat.cast_list_sum]
    have hmul : ∀ {α : Type} (l : List α) (g : α → ℝ) (K : ℝ),
        ((l.map fun β => g β * K).sum) = ((l.map g).sum) * K := by
      intro α l g K; induction l with
      | nil => simp
      | cons z zs ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]
    simp_rw [mul_assoc]
    have h1 := hmul (slotList (m.val - 2)) (fun β => ((Mat5.get (sliceU t cert G betaSum m β) p q : Nat) : ℝ)) (|w p| * |w q|)
    simpa only [List.map_map, Function.comp_def] using h1
  have hspec := specBound5_spec (degU_symm t cert G betaSum hm) w
  have hstep2 : ((m.val * (m.val - 1) : Nat) : ℝ) *
        |∑ s ∈ Finset.range N_SLOTS, c s * monom m.val s x| ≤
      ((rPowS t.r d : ℝ) / S_REAL) *
      (((specBound5 (degU t cert G betaSum m) : ℝ) * ∑ p : Fin 5, (w p) ^ 2) / (S_REAL * S_REAL)) := by
    refine le_trans habs_euler ?_
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hspec (mul_pos S_REAL_pos S_REAL_pos).le)
      (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le)
  have hdenom_pos_nat : 0 < Nat.mul (Nat.mul m.val (Nat.sub m.val 1)) SCALE := by
    simp only [nat_mul_eq, nat_sub_eq, SCALE_eq]
    exact Nat.mul_pos hfac_pos_nat (Nat.two_pow_pos 64)
  have hdiv_le : ((specBound5 (degU t cert G betaSum m) : ℝ) * (rPowS t.r d : ℝ)) /
        (((m.val * (m.val - 1) : Nat) : ℝ) * S_REAL) ≤
      (degEps t cert G betaSum m : ℝ) := by
    have hcast : (((Nat.mul (specBound5 (degU t cert G betaSum m)) (rPowS t.r d) : Nat) : ℝ) /
        ((Nat.mul (Nat.mul m.val (Nat.sub m.val 1)) SCALE : Nat) : ℝ)) =
        ((specBound5 (degU t cert G betaSum m) : ℝ) * (rPowS t.r d : ℝ)) /
        (((m.val * (m.val - 1) : Nat) : ℝ) * S_REAL) := by
      simp only [nat_mul_eq, nat_sub_eq, Nat.cast_mul, cast_SCALE]
    rw [← hcast]
    exact divCeil_spec hdenom_pos_nat
  have hN2_nn : 0 ≤ ∑ p : Fin 5, (w p) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← le_div_iff₀' hfac_pos] at hstep2
  calc |∑ s ∈ Finset.range N_SLOTS, c s * monom m.val s x|
      ≤ ((rPowS t.r d : ℝ) / S_REAL) *
        (((specBound5 (degU t cert G betaSum m) : ℝ) * ∑ p : Fin 5, (w p) ^ 2) / (S_REAL * S_REAL)) /
        ((m.val * (m.val - 1) : Nat) : ℝ) := hstep2
    _ = (((specBound5 (degU t cert G betaSum m) : ℝ) * (rPowS t.r d : ℝ)) /
          (((m.val * (m.val - 1) : Nat) : ℝ) * S_REAL)) / (S_REAL * S_REAL) *
          ∑ p : Fin 5, (w p) ^ 2 := by
        have hS := ne_of_gt S_REAL_pos
        have hF := ne_of_gt hfac_pos
        field_simp [hS, hF]
    _ ≤ (degEps t cert G betaSum m : ℝ) / (S_REAL * S_REAL) * ∑ p : Fin 5, (w p) ^ 2 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdiv_le (mul_pos S_REAL_pos S_REAL_pos).le) hN2_nn

private lemma normInf_sq_le_sum_sq (x : Fin 5 → ℝ) :
    (normInf x) ^ 2 ≤ ∑ i : Fin 5, (x i) ^ 2 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨(0 : Fin 5), Finset.mem_univ 0⟩ (fun j => |x j|)
  have heq : normInf x = |x i| := hi
  rw [heq, sq_abs]
  exact Finset.single_le_sum (f := fun j => (x j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private lemma m0_quad_eq (cert : LocalPosCert) (cEff : Nat)
    (hsymA : ∀ i j, cert.A2 i j = cert.A2 j i) (w : Fin 5 → ℝ) :
    let coreA : Mat5 Int := Mat5.ofSym fun i j => (cEff : Int) * cert.A2 i j
    let m0 : Mat5 Int := conjWTBW cert.W coreA
    let x : Fin 5 → ℝ := fun i => ∑ k : Fin 5, (cert.W i k : ℝ) / S32_REAL * w k
    (∑ p : Fin 5, ∑ q : Fin 5, ((Mat5.get m0 p q : Int) : ℝ) / (S_REAL * S_REAL) * w p * w q) =
    (cEff : ℝ) / S32_REAL * ∑ i : Fin 5, ∑ j : Fin 5, (cert.A2 i j : ℝ) / S32_REAL * x i * x j := by
  intro coreA m0 x
  have hsymC : ∀ i j, (cEff : Int) * cert.A2 i j = (cEff : Int) * cert.A2 j i :=
    fun i j => by rw [hsymA i j]
  have h1 : ∀ p q : Fin 5, ((Mat5.get m0 p q : Int) : ℝ) / (S_REAL * S_REAL) * w p * w q =
      ∑ i : Fin 5, ∑ j : Fin 5,
        ((cEff : ℝ) / S32_REAL) * ((cert.A2 i j : ℝ) / S32_REAL) *
        ((cert.W i p : ℝ) / S32_REAL * w p) * ((cert.W j q : ℝ) / S32_REAL * w q) := by
    intro p q
    rw [conjWTBW_get]
    simp only [Int.cast_sum, Int.cast_mul, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Mat5.get_ofSym hsymC]
    simp only [Int.cast_mul, Int.cast_natCast, ← S32_REAL_sq]
    have hS := ne_of_gt S32_REAL_pos
    field_simp [hS]
  simp_rw [h1]
  have hsw : ∀ p : Fin 5, (∑ q : Fin 5, ∑ i : Fin 5, ∑ j : Fin 5,
        ((cEff : ℝ) / S32_REAL) * ((cert.A2 i j : ℝ) / S32_REAL) *
        ((cert.W i p : ℝ) / S32_REAL * w p) * ((cert.W j q : ℝ) / S32_REAL * w q)) =
      ∑ i : Fin 5, ∑ j : Fin 5, ∑ q : Fin 5,
        ((cEff : ℝ) / S32_REAL) * ((cert.A2 i j : ℝ) / S32_REAL) *
        ((cert.W i p : ℝ) / S32_REAL * w p) * ((cert.W j q : ℝ) / S32_REAL * w q) := by
    intro p; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  simp_rw [hsw]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

private lemma wNormSq_bound (W : Fin 5 → Fin 5 → Int) (w : Fin 5 → ℝ) :
    let gw : Mat5 Nat := Mat5.ofSym fun a b => (sum5 fun i => W i a * W i b).natAbs
    let x : Fin 5 → ℝ := fun i => ∑ k : Fin 5, (W i k : ℝ) / S32_REAL * w k
    (∑ i : Fin 5, (x i) ^ 2) ≤ (specBound5 gw : ℝ) / S_REAL * ∑ p : Fin 5, (w p) ^ 2 := by
  intro gw x
  have hsymG : ∀ a b, (sum5 fun i => W i a * W i b).natAbs = (sum5 fun i => W i b * W i a).natAbs := by
    intro a b; congr 1
    simp only [sum5_eq]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hsq : (∑ i : Fin 5, (x i) ^ 2) =
      ∑ a : Fin 5, ∑ b : Fin 5, ((sum5 fun i => W i a * W i b : Int) : ℝ) / S_REAL * w a * w b := by
    have hpt : ∀ i : Fin 5, (x i) ^ 2 =
        ∑ a : Fin 5, ∑ b : Fin 5, ((W i a : ℝ) * (W i b : ℝ)) / S_REAL * w a * w b := by
      intro i
      dsimp only [x]
      rw [pow_two, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← S32_REAL_sq]
      have hS := ne_of_gt S32_REAL_pos
      field_simp [hS]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [sum5_eq, Int.cast_sum, Int.cast_mul, Finset.sum_div, Finset.sum_mul]
  calc (∑ i : Fin 5, (x i) ^ 2)
      ≤ |∑ i : Fin 5, (x i) ^ 2| := le_abs_self _
    _ = |∑ a : Fin 5, ∑ b : Fin 5, ((sum5 fun i => W i a * W i b : Int) : ℝ) / S_REAL * w a * w b| := by
        rw [hsq]
    _ ≤ ∑ a : Fin 5, ∑ b : Fin 5, ((Mat5.get gw a b : Nat) : ℝ) / S_REAL * |w a| * |w b| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b _ => ?_)
        rw [abs_mul, abs_mul, abs_div, abs_of_pos S_REAL_pos, Mat5.get_ofSym hsymG]
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    _ = (∑ a : Fin 5, ∑ b : Fin 5, ((Mat5.get gw a b : Nat) : ℝ) * |w a| * |w b|) / S_REAL := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun b _ => by ring
    _ ≤ ((specBound5 gw : ℝ) * ∑ p : Fin 5, (w p) ^ 2) / S_REAL :=
        div_le_div_of_nonneg_right (specBound5_spec (Mat5.ofSym_symm _) w) S_REAL_pos.le
    _ = (specBound5 gw : ℝ) / S_REAL * ∑ p : Fin 5, (w p) ^ 2 := by ring

private lemma real_pos_of_decomp {f s r2 r3 r4 r5 r6 r7 e0 L e2 e3 e4 e5 e6 e7 eR : ℝ}
    (hd : f = s + r2 + r3 + r4 + r5 + r6 + r7 + e0)
    (hs : L ≤ s) (h2 : -e2 ≤ r2) (h3 : -e3 ≤ r3) (h4 : -e4 ≤ r4)
    (h5 : -e5 ≤ r5) (h6 : -e6 ≤ r6) (h7 : -e7 ≤ r7) (he : -eR ≤ e0)
    (hpos : 0 < L - e2 - e3 - e4 - e5 - e6 - e7 - eR) : 0 < f := by linarith

/-- Main verified local positivity theorem: if `t` rigorously encloses `f` on `[-r, r]^5`,
    `f` vanishes to 1st order at `0` (`a 0 0 = 0` and `a 1 (unitSlot i) = 0`), and the
    pure-kernel verifier `checkLocalPos5 t cert = true`, then `0 < f x` for all `x ∈ [-r, r]^5 \ {0}`! -/
theorem checkLocalPos5_sound {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    {a : Fin 8 → Nat → ℝ} (hs : SoundWith t r_real f a)
    (ha0 : a 0 0 = 0) (ha1 : ∀ i : Fin 5, a 1 (unitSlot i) = 0)
    (cert : LocalPosCert) (hchk : checkLocalPos5 t cert = true) :
    ∀ x : Fin 5 → ℝ, (∀ i, |x i| ≤ r_real) → (∃ i, x i ≠ 0) → 0 < f x := by
  -- Unpack every checked condition from `checkLocalPos5`
  have hconds :
      isSym5 cert.A2 = true ∧
      shiftCeilS (Nat.mul (rPowS t.r 2) (sum5 cert.beta)) < cert.cNum ∧
      (0 : Int) < gershLower5 (conjWTBW cert.W (Mat5.ofSym fun i j =>
        ((Nat.sub cert.cNum (shiftCeilS (Nat.mul (rPowS t.r 2) (sum5 cert.beta))) : Nat) : Int) * cert.A2 i j)) ∧
      ((Nat.add (degEps t cert (gramMatrix cert.cRows) (sum5 cert.beta) 2)
        (Nat.add (degEps t cert (gramMatrix cert.cRows) (sum5 cert.beta) 3)
          (Nat.add (degEps t cert (gramMatrix cert.cRows) (sum5 cert.beta) 4)
            (Nat.add (degEps t cert (gramMatrix cert.cRows) (sum5 cert.beta) 5)
              (Nat.add (degEps t cert (gramMatrix cert.cRows) (sum5 cert.beta) 6)
                (Nat.add (degEps t cert (gramMatrix cert.cRows) (sum5 cert.beta) 7)
                  (shiftCeilS (Nat.mul (Nat.mul t.R (rPowS t.r 6))
                    (specBound5 (Mat5.ofSym fun p q => (sum5 fun i => cert.W i p * cert.W i q).natAbs))))))))) : Int)
      < gershLower5 (conjWTBW cert.W (Mat5.ofSym fun i j =>
        ((Nat.sub cert.cNum (shiftCeilS (Nat.mul (rPowS t.r 2) (sum5 cert.beta))) : Nat) : Int) * cert.A2 i j))) := by
    unfold checkLocalPos5 at hchk
    dsimp only at hchk
    split_ifs at hchk with h1 h2 h3 h4
    exact ⟨by simpa using h2, by simpa [Nat.blt_eq] using h3, Int.not_le.mp h4, of_decide_eq_true hchk⟩
  obtain ⟨hsym_b, hdrop_lt, hlmin_pos, hetot_lt⟩ := hconds
  have hsymA : ∀ i j, cert.A2 i j = cert.A2 j i := isSym5_iff.mp hsym_b
  set betaSum := sum5 cert.beta
  set drop := shiftCeilS (Nat.mul (rPowS t.r 2) betaSum)
  set cEff := Nat.sub cert.cNum drop
  set coreA : Mat5 Int := Mat5.ofSym fun i j => (cEff : Int) * cert.A2 i j
  set m0 : Mat5 Int := conjWTBW cert.W coreA
  set lmin : Int := gershLower5 m0
  set G := gramMatrix cert.cRows
  set gw : Mat5 Nat := Mat5.ofSym fun p q => (sum5 fun i => cert.W i p * cert.W i q).natAbs
  set wNormSq := specBound5 gw
  set eRem := shiftCeilS (Nat.mul (Nat.mul t.R (rPowS t.r 6)) wNormSq)
  have hcEff_pos_nat : 0 < cEff := Nat.sub_pos_of_lt hdrop_lt
  have hcEff_pos : (0 : ℝ) < (cEff : ℝ) / S32_REAL := div_pos (Nat.cast_pos.mpr hcEff_pos_nat) S32_REAL_pos
  have hlmin_posR : (0 : ℝ) < (lmin : ℝ) := Int.cast_pos.mpr hlmin_pos
  have hm0_sym : ∀ p q, Mat5.get m0 p q = Mat5.get m0 q p := conjWTBW_symm cert.W (Mat5.ofSym_symm _)
  -- Step 1: Coercivity of `m0` and automatic surjectivity of `W`
  have hm0_coercive : ∀ w : Fin 5 → ℝ,
      (lmin : ℝ) / (S_REAL * S_REAL) * (∑ p : Fin 5, (w p) ^ 2) ≤
      (cEff : ℝ) / S32_REAL *
        ∑ i : Fin 5, ∑ j : Fin 5, (cert.A2 i j : ℝ) / S32_REAL *
          (∑ k : Fin 5, (cert.W i k : ℝ) / S32_REAL * w k) *
          (∑ k : Fin 5, (cert.W j k : ℝ) / S32_REAL * w k) := by
    intro w
    rw [← m0_quad_eq cert cEff hsymA w]
    have hgl := quad_form_gersh_lower (M := fun p q => ((Mat5.get m0 p q : Int) : ℝ))
      (fun p q => by exact_mod_cast hm0_sym p q) (gershLower5_le m0) w
    have hdiv := div_le_div_of_nonneg_right hgl (mul_pos S_REAL_pos S_REAL_pos).le
    have hrew : (∑ p : Fin 5, ∑ q : Fin 5, ((Mat5.get m0 p q : Int) : ℝ) * w p * w q) / (S_REAL * S_REAL) =
        ∑ p : Fin 5, ∑ q : Fin 5, ((Mat5.get m0 p q : Int) : ℝ) / (S_REAL * S_REAL) * w p * w q := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hrew] at hdiv
    have halg : (lmin : ℝ) * (∑ p : Fin 5, (w p) ^ 2) / (S_REAL * S_REAL) =
      (lmin : ℝ) / (S_REAL * S_REAL) * (∑ p : Fin 5, (w p) ^ 2) := by ring
    linarith only [hdiv, halg]
  have hsurj : ∀ x : Fin 5 → ℝ, ∃ w : Fin 5 → ℝ,
      ∀ i : Fin 5, x i = ∑ k : Fin 5, (cert.W i k : ℝ) / S32_REAL * w k := by
    refine surjective_of_quad_pos (W := fun i k => (cert.W i k : ℝ) / S32_REAL)
      (A := fun i j => (cEff : ℝ) / S32_REAL * ((cert.A2 i j : ℝ) / S32_REAL)) fun w ⟨p0, hp0⟩ => ?_
    have hw_pos : 0 < ∑ p : Fin 5, (w p) ^ 2 :=
      lt_of_lt_of_le (sq_pos_of_ne_zero hp0)
        (Finset.single_le_sum (f := fun p => (w p) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ p0))
    have hlt : 0 < (lmin : ℝ) / (S_REAL * S_REAL) * ∑ p : Fin 5, (w p) ^ 2 :=
      mul_pos (div_pos hlmin_posR (mul_pos S_REAL_pos S_REAL_pos)) hw_pos
    have hco := hm0_coercive w
    have hmul : (cEff : ℝ) / S32_REAL *
          ∑ i : Fin 5, ∑ j : Fin 5, (cert.A2 i j : ℝ) / S32_REAL *
            (∑ k : Fin 5, (cert.W i k : ℝ) / S32_REAL * w k) *
            (∑ k : Fin 5, (cert.W j k : ℝ) / S32_REAL * w k) =
        ∑ i : Fin 5, ∑ j : Fin 5, ((cEff : ℝ) / S32_REAL * ((cert.A2 i j : ℝ) / S32_REAL)) *
          (∑ k : Fin 5, (cert.W i k : ℝ) / S32_REAL * w k) *
          (∑ k : Fin 5, (cert.W j k : ℝ) / S32_REAL * w k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith only [hlt, hco, hmul]
  -- Step 2: Prove `0 < f x` for any nonzero `x ∈ [-r_real, r_real]^5`
  intro x hx hne
  obtain ⟨w, hw⟩ := hsurj x
  have hx_eq : x = fun i => ∑ k : Fin 5, (cert.W i k : ℝ) / S32_REAL * w k := funext hw
  have hw_nz : ∃ p : Fin 5, w p ≠ 0 := by
    rcases hne with ⟨i0, hi0⟩
    by_contra hall; push Not at hall
    exact hi0 (by rw [hw i0]; simp [hall])
  rcases hw_nz with ⟨p0, hp0⟩
  have hN2_pos : 0 < ∑ p : Fin 5, (w p) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hp0)
      (Finset.single_le_sum (f := fun p => (w p) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ p0))
  set N2 := ∑ p : Fin 5, (w p) ^ 2
  set qA := ∑ i : Fin 5, ∑ j : Fin 5, (cert.A2 i j : ℝ) / S32_REAL * x i * x j
  have hco_x : (lmin : ℝ) / (S_REAL * S_REAL) * N2 ≤ (cEff : ℝ) / S32_REAL * qA := by
    have h := hm0_coercive w
    have hq_eq : (∑ i : Fin 5, ∑ j : Fin 5, (cert.A2 i j : ℝ) / S32_REAL *
          (∑ k : Fin 5, (cert.W i k : ℝ) / S32_REAL * w k) *
          (∑ k : Fin 5, (cert.W j k : ℝ) / S32_REAL * w k)) = qA := by
      dsimp only [qA]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hw i, hw j]
    rwa [hq_eq] at h
  have hqA_nn : 0 ≤ qA := by
    have hpos : 0 ≤ (cEff : ℝ) / S32_REAL * qA :=
      le_trans (mul_nonneg (div_nonneg hlmin_posR.le (mul_pos S_REAL_pos S_REAL_pos).le) hN2_pos.le) hco_x
    exact nonneg_of_mul_nonneg_right hpos hcEff_pos
  -- Step 3: Effective box-weight drop bound
  have hdrop_le : r_real ^ 2 * (∑ k : Fin 5, (cert.beta k : ℝ) / S32_REAL) ≤ (drop : ℝ) / S32_REAL := by
    have hbeta_sum : (∑ k : Fin 5, (cert.beta k : ℝ) / S32_REAL) = (betaSum : ℝ) / S32_REAL := by
      rw [← Finset.sum_div]; congr 1
      dsimp only [betaSum]; rw [sum5_eq, Nat.cast_sum]
    rw [hbeta_sum]
    calc r_real ^ 2 * ((betaSum : ℝ) / S32_REAL)
        ≤ ((rPowS t.r 2 : ℝ) / S_REAL) * ((betaSum : ℝ) / S32_REAL) :=
          mul_le_mul_of_nonneg_right (rPowS_spec hs.r_nonneg hs.r_bound 2)
            (div_nonneg (Nat.cast_nonneg _) S32_REAL_pos.le)
      _ = ((Nat.mul (rPowS t.r 2) betaSum : Nat) : ℝ) / (S_REAL * S_REAL) * S32_REAL := by
          rw [nat_mul_eq, Nat.cast_mul, ← S32_REAL_sq]
          have hS := ne_of_gt S32_REAL_pos
          field_simp [hS]
      _ ≤ ((drop : ℝ) / S_REAL) * S32_REAL :=
          mul_le_mul_of_nonneg_right (shiftCeilS_spec _) S32_REAL_pos.le
      _ = (drop : ℝ) / S32_REAL := by
          rw [← S32_REAL_sq]
          have hS := ne_of_gt S32_REAL_pos
          field_simp [hS]
  have hc_minus_drop : (cEff : ℝ) / S32_REAL ≤
      (cert.cNum : ℝ) / S32_REAL - r_real ^ 2 * (∑ k : Fin 5, (cert.beta k : ℝ) / S32_REAL) := by
    have hsub : (cEff : ℝ) / S32_REAL = (cert.cNum : ℝ) / S32_REAL - (drop : ℝ) / S32_REAL := by
      dsimp only [cEff]
      rw [nat_sub_eq, Nat.cast_sub (le_of_lt hdrop_lt), sub_div]
    linarith only [hsub, hdrop_le]
  have hbox_nn : 0 ≤ (∑ k : Fin 5, (cert.beta k : ℝ) / S32_REAL * (r_real ^ 2 - (x k) ^ 2)) * qA := by
    refine mul_nonneg (Finset.sum_nonneg fun k _ => ?_) hqA_nn
    refine mul_nonneg (div_nonneg (Nat.cast_nonneg _) S32_REAL_pos.le) ?_
    have hk := hx k
    have hsq : (x k) ^ 2 ≤ r_real ^ 2 := by
      rw [← sq_abs (x k)]; exact pow_le_pow_left₀ (abs_nonneg _) hk 2
    linarith only [hsq]
  have hsos_nn : 0 ≤ (cert.cRows.map fun r =>
      (∑ p : Fin 20, (rowGet r p : ℝ) / S32_REAL * monom (basisDeg p) (basisSlot p) x) ^ 2).sum := by
    refine List.sum_nonneg fun v hv => ?_
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hv
    exact sq_nonneg _
  -- Step 4: Subtracted polynomial lower bound `sub_2 + sub_3 + sub_4 ≥ (lmin / S^2) * N2`
  set subSum :=
    (∑ s ∈ Finset.range N_SLOTS, (subCoeff cert G betaSum 2 s : ℝ) / S_REAL * monom 2 s x) +
    (∑ s ∈ Finset.range N_SLOTS, (subCoeff cert G betaSum 3 s : ℝ) / S_REAL * monom 3 s x) +
    (∑ s ∈ Finset.range N_SLOTS, (subCoeff cert G betaSum 4 s : ℝ) / S_REAL * monom 4 s x)
  have hsub_ge : (lmin : ℝ) / (S_REAL * S_REAL) * N2 ≤ subSum := by
    dsimp only [subSum]
    have h2 : (∑ s ∈ Finset.range N_SLOTS, (subCoeff cert G betaSum 2 s : ℝ) / S_REAL * monom 2 s x) =
        (∑ s ∈ Finset.range N_SLOTS, (sosCoeff G 2 s : ℝ) / S_REAL * monom 2 s x) +
        (∑ s ∈ Finset.range N_SLOTS, (quadSubCoeff cert s : ℝ) / S_REAL * monom 2 s x) := by
      have hpt : ∀ s, (subCoeff cert G betaSum 2 s : ℝ) / S_REAL * monom 2 s x =
          (sosCoeff G 2 s : ℝ) / S_REAL * monom 2 s x + (quadSubCoeff cert s : ℝ) / S_REAL * monom 2 s x := by
        intro s
        have heq : subCoeff cert G betaSum 2 s = sosCoeff G 2 s + quadSubCoeff cert s := rfl
        rw [heq, Int.cast_add]; ring
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => hpt s
    have h3 : (∑ s ∈ Finset.range N_SLOTS, (subCoeff cert G betaSum 3 s : ℝ) / S_REAL * monom 3 s x) =
        (∑ s ∈ Finset.range N_SLOTS, (sosCoeff G 3 s : ℝ) / S_REAL * monom 3 s x) :=
      Finset.sum_congr rfl fun _ _ => rfl
    have h4 : (∑ s ∈ Finset.range N_SLOTS, (subCoeff cert G betaSum 4 s : ℝ) / S_REAL * monom 4 s x) =
        (∑ s ∈ Finset.range N_SLOTS, (sosCoeff G 4 s : ℝ) / S_REAL * monom 4 s x) +
        (∑ s ∈ Finset.range N_SLOTS, (boxSubCoeff cert betaSum s : ℝ) / S_REAL * monom 4 s x) := by
      have hpt : ∀ s, (subCoeff cert G betaSum 4 s : ℝ) / S_REAL * monom 4 s x =
          (sosCoeff G 4 s : ℝ) / S_REAL * monom 4 s x + (boxSubCoeff cert betaSum s : ℝ) / S_REAL * monom 4 s x := by
        intro s
        have heq : subCoeff cert G betaSum 4 s = sosCoeff G 4 s + boxSubCoeff cert betaSum s := rfl
        rw [heq, Int.cast_add]; ring
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => hpt s
    rw [h2, h3, h4]
    have hre :
        ((∑ s ∈ Finset.range N_SLOTS, (sosCoeff G 2 s : ℝ) / S_REAL * monom 2 s x) +
         (∑ s ∈ Finset.range N_SLOTS, (quadSubCoeff cert s : ℝ) / S_REAL * monom 2 s x)) +
        (∑ s ∈ Finset.range N_SLOTS, (sosCoeff G 3 s : ℝ) / S_REAL * monom 3 s x) +
        ((∑ s ∈ Finset.range N_SLOTS, (sosCoeff G 4 s : ℝ) / S_REAL * monom 4 s x) +
         (∑ s ∈ Finset.range N_SLOTS, (boxSubCoeff cert betaSum s : ℝ) / S_REAL * monom 4 s x)) =
        ((∑ s ∈ Finset.range N_SLOTS, (sosCoeff G 2 s : ℝ) / S_REAL * monom 2 s x) +
         (∑ s ∈ Finset.range N_SLOTS, (sosCoeff G 3 s : ℝ) / S_REAL * monom 3 s x) +
         (∑ s ∈ Finset.range N_SLOTS, (sosCoeff G 4 s : ℝ) / S_REAL * monom 4 s x)) +
        ((∑ s ∈ Finset.range N_SLOTS, (quadSubCoeff cert s : ℝ) / S_REAL * monom 2 s x) +
         (∑ s ∈ Finset.range N_SLOTS, (boxSubCoeff cert betaSum s : ℝ) / S_REAL * monom 4 s x)) := by ring
    rw [hre, sos_poly_eq_sum_sq cert.cRows x, quadSubCoeff_poly_eq cert x,
        boxSubCoeff_poly_eq cert (rfl : betaSum = sum5 cert.beta) x]
    have hquad_box : (cert.cNum : ℝ) / S32_REAL * qA + -(∑ k : Fin 5, (cert.beta k : ℝ) / S32_REAL * (x k) ^ 2) * qA =
        ((cert.cNum : ℝ) / S32_REAL - r_real ^ 2 * ∑ k : Fin 5, (cert.beta k : ℝ) / S32_REAL) * qA +
        (∑ k : Fin 5, (cert.beta k : ℝ) / S32_REAL * (r_real ^ 2 - (x k) ^ 2)) * qA := by
      have hsum_id : (∑ k : Fin 5, (cert.beta k : ℝ) / S32_REAL * (r_real ^ 2 - (x k) ^ 2)) =
          r_real ^ 2 * (∑ k : Fin 5, (cert.beta k : ℝ) / S32_REAL) -
          (∑ k : Fin 5, (cert.beta k : ℝ) / S32_REAL * (x k) ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hsum_id]; ring
    rw [hquad_box]
    have hcore_le : (cEff : ℝ) / S32_REAL * qA ≤
        ((cert.cNum : ℝ) / S32_REAL - r_real ^ 2 * ∑ k : Fin 5, (cert.beta k : ℝ) / S32_REAL) * qA :=
      mul_le_mul_of_nonneg_right hc_minus_drop hqA_nn
    linarith only [hco_x, hcore_le, hbox_nn, hsos_nn]
  -- Step 5: Residual bounds for degrees `2..7` and remainder `E(x)`
  have hx_bd' : ∀ i : Fin 5, |∑ k : Fin 5, (cert.W i k : ℝ) / S32_REAL * w k| ≤ r_real := by
    intro i; rw [← hw i]; exact hx i
  have heps : ∀ (m : Fin 8), 2 ≤ m.val →
      |∑ s ∈ Finset.range N_SLOTS, (a m s - (subCoeff cert G betaSum m s : ℝ) / S_REAL) * monom m.val s x| ≤
      (degEps t cert G betaSum m : ℝ) / (S_REAL * S_REAL) * N2 := by
    intro m hm
    have h := degEps_bound hs cert betaSum hm hx_bd'
    simpa only [← hx_eq] using h
  have hrem_bd : |f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x| ≤
      (eRem : ℝ) / (S_REAL * S_REAL) * N2 := by
    have hnx : normInf x ≤ r_real := normInf_le_iff.mpr hx
    have hpow8 : (normInf x) ^ 8 ≤ ((rPowS t.r 6 : ℝ) / S_REAL) * ((wNormSq : ℝ) / S_REAL * N2) := by
      have h1 : (normInf x) ^ 8 = (normInf x) ^ 6 * (normInf x) ^ 2 := by ring
      have h6 : (normInf x) ^ 6 ≤ (rPowS t.r 6 : ℝ) / S_REAL :=
        le_trans (pow_le_pow_left₀ (normInf_nonneg x) hnx 6) (rPowS_spec hs.r_nonneg hs.r_bound 6)
      have h2 : (normInf x) ^ 2 ≤ (wNormSq : ℝ) / S_REAL * N2 := by
        have hw_bd := wNormSq_bound cert.W w
        rw [← hx_eq] at hw_bd
        exact le_trans (normInf_sq_le_sum_sq x) hw_bd
      rw [h1]
      exact mul_le_mul h6 h2 (sq_nonneg _) (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le)
    calc |f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
        ≤ (t.R : ℝ) / S_REAL * (normInf x) ^ 8 := hs.rem_bound x hx
      _ ≤ (t.R : ℝ) / S_REAL * (((rPowS t.r 6 : ℝ) / S_REAL) * ((wNormSq : ℝ) / S_REAL * N2)) :=
          mul_le_mul_of_nonneg_left hpow8 (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le)
      _ = (((Nat.mul (Nat.mul t.R (rPowS t.r 6)) wNormSq : Nat) : ℝ) / (S_REAL * S_REAL)) / S_REAL * N2 := by
          simp only [nat_mul_eq, Nat.cast_mul]; ring
      _ ≤ ((eRem : ℝ) / S_REAL) / S_REAL * N2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (shiftCeilS_spec _) S_REAL_pos.le) hN2_pos.le
      _ = (eRem : ℝ) / (S_REAL * S_REAL) * N2 := by ring
  -- Step 6: Degree 0 & 1 vanish, combine everything!
  have hdeg0 : (∑ s ∈ Finset.range N_SLOTS, a 0 s * monom (0 : Fin 8).val s x) = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hs0 : s = 0
    · subst hs0; rw [ha0, zero_mul]
    · have hnv : ¬ validSlot 0 s := by
        intro hv; have hr := slot_reconstruct hv.1; have hsum : e0Of s + e1Of s + e2Of s + e3Of s ≤ 0 := hv.2
        simp only [slotIdx, nat_add_eq, nat_mul_eq] at hr; omega
      rw [hs.a_supp 0 s hnv, zero_mul]
  have hdeg1 : (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom (1 : Fin 8).val s x) = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hv : validSlot 1 s
    · obtain ⟨i, rfl⟩ := validSlot_one_iff.mp hv
      rw [ha1 i, zero_mul]
    · rw [hs.a_supp 1 s hv, zero_mul]
  set r2 := ∑ s ∈ Finset.range N_SLOTS, (a 2 s - (subCoeff cert G betaSum 2 s : ℝ) / S_REAL) * monom (2 : Fin 8).val s x
  set r3 := ∑ s ∈ Finset.range N_SLOTS, (a 3 s - (subCoeff cert G betaSum 3 s : ℝ) / S_REAL) * monom (3 : Fin 8).val s x
  set r4 := ∑ s ∈ Finset.range N_SLOTS, (a 4 s - (subCoeff cert G betaSum 4 s : ℝ) / S_REAL) * monom (4 : Fin 8).val s x
  set r5 := ∑ s ∈ Finset.range N_SLOTS, (a 5 s - (subCoeff cert G betaSum 5 s : ℝ) / S_REAL) * monom (5 : Fin 8).val s x
  set r6 := ∑ s ∈ Finset.range N_SLOTS, (a 6 s - (subCoeff cert G betaSum 6 s : ℝ) / S_REAL) * monom (6 : Fin 8).val s x
  set r7 := ∑ s ∈ Finset.range N_SLOTS, (a 7 s - (subCoeff cert G betaSum 7 s : ℝ) / S_REAL) * monom (7 : Fin 8).val s x
  set e0 := f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x
  have hdecomp : f x = subSum + r2 + r3 + r4 + r5 + r6 + r7 + e0 := by
    have hp_split : ∀ (m : Fin 8),
        (∑ s ∈ Finset.range N_SLOTS, a m s * monom m.val s x) =
        (∑ s ∈ Finset.range N_SLOTS, (subCoeff cert G betaSum m s : ℝ) / S_REAL * monom m.val s x) +
        (∑ s ∈ Finset.range N_SLOTS, (a m s - (subCoeff cert G betaSum m s : ℝ) / S_REAL) * monom m.val s x) := by
      intro m
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    have hsub5 : (∑ s ∈ Finset.range N_SLOTS, (subCoeff cert G betaSum 5 s : ℝ) / S_REAL * monom (5 : Fin 8).val s x) = 0 :=
      Finset.sum_eq_zero fun s _ => by change ((0 : Int) : ℝ) / S_REAL * _ = 0; simp
    have hsub6 : (∑ s ∈ Finset.range N_SLOTS, (subCoeff cert G betaSum 6 s : ℝ) / S_REAL * monom (6 : Fin 8).val s x) = 0 :=
      Finset.sum_eq_zero fun s _ => by change ((0 : Int) : ℝ) / S_REAL * _ = 0; simp
    have hsub7 : (∑ s ∈ Finset.range N_SLOTS, (subCoeff cert G betaSum 7 s : ℝ) / S_REAL * monom (7 : Fin 8).val s x) = 0 :=
      Finset.sum_eq_zero fun s _ => by change ((0 : Int) : ℝ) / S_REAL * _ = 0; simp
    have hsub2' : (∑ s ∈ Finset.range N_SLOTS, (subCoeff cert G betaSum 2 s : ℝ) / S_REAL * monom (2 : Fin 8).val s x) =
        (∑ s ∈ Finset.range N_SLOTS, (subCoeff cert G betaSum 2 s : ℝ) / S_REAL * monom 2 s x) := by
      rw [show (2 : Fin 8).val = 2 from rfl]
    have hsub3' : (∑ s ∈ Finset.range N_SLOTS, (subCoeff cert G betaSum 3 s : ℝ) / S_REAL * monom (3 : Fin 8).val s x) =
        (∑ s ∈ Finset.range N_SLOTS, (subCoeff cert G betaSum 3 s : ℝ) / S_REAL * monom 3 s x) := by
      rw [show (3 : Fin 8).val = 3 from rfl]
    have hsub4' : (∑ s ∈ Finset.range N_SLOTS, (subCoeff cert G betaSum 4 s : ℝ) / S_REAL * monom (4 : Fin 8).val s x) =
        (∑ s ∈ Finset.range N_SLOTS, (subCoeff cert G betaSum 4 s : ℝ) / S_REAL * monom 4 s x) := by
      rw [show (4 : Fin 8).val = 4 from rfl]
    have hsum8 : (∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) =
        subSum + r2 + r3 + r4 + r5 + r6 + r7 := by
      rw [Fin.sum_univ_eight, hdeg0, hdeg1, zero_add, zero_add,
          hp_split 2, hp_split 3, hp_split 4, hp_split 5, hp_split 6, hp_split 7,
          hsub2', hsub3', hsub4', hsub5, hsub6, hsub7, zero_add, zero_add, zero_add]
      dsimp only [subSum, r2, r3, r4, r5, r6, r7]; ring
    dsimp only [e0]; rw [hsum8]; ring
  have hr2 : -((degEps t cert G betaSum 2 : ℝ) / (S_REAL * S_REAL) * N2) ≤ r2 := neg_le_of_abs_le (heps 2 (by decide))
  have hr3 : -((degEps t cert G betaSum 3 : ℝ) / (S_REAL * S_REAL) * N2) ≤ r3 := neg_le_of_abs_le (heps 3 (by decide))
  have hr4 : -((degEps t cert G betaSum 4 : ℝ) / (S_REAL * S_REAL) * N2) ≤ r4 := neg_le_of_abs_le (heps 4 (by decide))
  have hr5 : -((degEps t cert G betaSum 5 : ℝ) / (S_REAL * S_REAL) * N2) ≤ r5 := neg_le_of_abs_le (heps 5 (by decide))
  have hr6 : -((degEps t cert G betaSum 6 : ℝ) / (S_REAL * S_REAL) * N2) ≤ r6 := neg_le_of_abs_le (heps 6 (by decide))
  have hr7 : -((degEps t cert G betaSum 7 : ℝ) / (S_REAL * S_REAL) * N2) ≤ r7 := neg_le_of_abs_le (heps 7 (by decide))
  have he0_bd : -((eRem : ℝ) / (S_REAL * S_REAL) * N2) ≤ e0 := neg_le_of_abs_le hrem_bd
  have hetot_ltR :
      (degEps t cert G betaSum 2 : ℝ) + (degEps t cert G betaSum 3 : ℝ) +
      (degEps t cert G betaSum 4 : ℝ) + (degEps t cert G betaSum 5 : ℝ) +
      (degEps t cert G betaSum 6 : ℝ) + (degEps t cert G betaSum 7 : ℝ) +
      (eRem : ℝ) < (lmin : ℝ) := by
    have hR : ((Nat.add (degEps t cert G betaSum 2)
        (Nat.add (degEps t cert G betaSum 3)
          (Nat.add (degEps t cert G betaSum 4)
            (Nat.add (degEps t cert G betaSum 5)
              (Nat.add (degEps t cert G betaSum 6)
                (Nat.add (degEps t cert G betaSum 7) eRem))))) : Int) : ℝ) < (lmin : ℝ) := by
      exact_mod_cast hetot_lt
    simp only [nat_add_eq] at hR
    push_cast at hR
    linarith only [hR]
  have hmargin_pos : 0 < ((lmin : ℝ) -
      ((degEps t cert G betaSum 2 : ℝ) + (degEps t cert G betaSum 3 : ℝ) +
       (degEps t cert G betaSum 4 : ℝ) + (degEps t cert G betaSum 5 : ℝ) +
       (degEps t cert G betaSum 6 : ℝ) + (degEps t cert G betaSum 7 : ℝ) +
       (eRem : ℝ))) / (S_REAL * S_REAL) * N2 :=
    mul_pos (div_pos (by linarith only [hetot_ltR]) (mul_pos S_REAL_pos S_REAL_pos)) hN2_pos
  have hsum_div : ((lmin : ℝ) -
      ((degEps t cert G betaSum 2 : ℝ) + (degEps t cert G betaSum 3 : ℝ) +
       (degEps t cert G betaSum 4 : ℝ) + (degEps t cert G betaSum 5 : ℝ) +
       (degEps t cert G betaSum 6 : ℝ) + (degEps t cert G betaSum 7 : ℝ) +
       (eRem : ℝ))) / (S_REAL * S_REAL) * N2 =
      (lmin : ℝ) / (S_REAL * S_REAL) * N2 -
      (degEps t cert G betaSum 2 : ℝ) / (S_REAL * S_REAL) * N2 -
      (degEps t cert G betaSum 3 : ℝ) / (S_REAL * S_REAL) * N2 -
      (degEps t cert G betaSum 4 : ℝ) / (S_REAL * S_REAL) * N2 -
      (degEps t cert G betaSum 5 : ℝ) / (S_REAL * S_REAL) * N2 -
      (degEps t cert G betaSum 6 : ℝ) / (S_REAL * S_REAL) * N2 -
      (degEps t cert G betaSum 7 : ℝ) / (S_REAL * S_REAL) * N2 -
      (eRem : ℝ) / (S_REAL * S_REAL) * N2 := by ring
  exact real_pos_of_decomp hdecomp hsub_ge hr2 hr3 hr4 hr5 hr6 hr7 he0_bd
    (by rw [← hsum_div]; exact hmargin_pos)

/-- Convenience wrapper for `checkLocalPos5_sound` using quadratic vanishing along the 5 axes. -/
theorem checkLocalPos5_sound_of_quad {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    (ht : Sound t r_real f) (hr : 0 < r_real) (hf0 : f 0 = 0)
    (hquad : ∀ i : Fin 5, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |s| ≤ r_real →
      |f (fun j => if j = i then s else 0)| ≤ C * s ^ 2)
    (cert : LocalPosCert) (hchk : checkLocalPos5 t cert = true) :
    ∀ x : Fin 5 → ℝ, (∀ i, |x i| ≤ r_real) → (∃ i, x i ≠ 0) → 0 < f x := by
  rcases ht with ⟨a, hs⟩
  obtain ⟨ha0, ha1⟩ := hs.vanishes_deg01_of_quad hr hf0 hquad
  exact checkLocalPos5_sound hs ha0 ha1 cert hchk

/-- Convenience wrapper for `checkLocalPos5_sound` using zero partial derivatives at `0`. -/
theorem checkLocalPos5_sound_of_hasDerivAt {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    (ht : Sound t r_real f) (hr : 0 < r_real) (hf0 : f 0 = 0)
    (hderiv : ∀ i : Fin 5, HasDerivAt (fun s : ℝ => f (fun j => if j = i then s else 0)) 0 0)
    (cert : LocalPosCert) (hchk : checkLocalPos5 t cert = true) :
    ∀ x : Fin 5 → ℝ, (∀ i, |x i| ≤ r_real) → (∃ i, x i ≠ 0) → 0 < f x := by
  rcases ht with ⟨a, hs⟩
  obtain ⟨ha0, ha1⟩ := hs.vanishes_deg01_of_hasDerivAt hr hf0 hderiv
  exact checkLocalPos5_sound hs ha0 ha1 cert hchk

/-! ## Section 5: Compositional `SoundIfOk` API & End-to-End Pure-Kernel Self-Test

`SoundIfOk t r_real f` (`t.ok = true → Sound t r_real f`) lets callers build large rational
expression trees with **zero** manual `.ok = true` threading; the single top-level call
`checkLocalPos5 t cert = true` (discharged once by `decide +kernel`) proves `t.ok = true`
and automatically validates every intermediate operation in the tree.
-/

lemma ok_of_checkLocalPos5 {t : HTaylor5} {cert : LocalPosCert}
    (hchk : checkLocalPos5 t cert = true) : t.ok = true := by
  unfold checkLocalPos5 at hchk
  cases h : t.ok
  · simp [h] at hchk
  · rfl

lemma ok_of_add_left {t u : HTaylor5} (h : (add t u).ok = true) : t.ok = true :=
  add_ok_left h

lemma ok_of_add_right {t u : HTaylor5} (h : (add t u).ok = true) : u.ok = true :=
  add_ok_right h

lemma ok_of_neg {t : HTaylor5} (h : (neg t).ok = true) : t.ok = true := h

lemma ok_of_sub_left {t u : HTaylor5} (h : (sub t u).ok = true) : t.ok = true :=
  add_ok_left (u := neg u) h

lemma ok_of_sub_right {t u : HTaylor5} (h : (sub t u).ok = true) : u.ok = true :=
  ok_of_neg (add_ok_right (u := neg u) h)

lemma ok_of_mul_left {t u : HTaylor5} (h : (mul t u).ok = true) : t.ok = true :=
  mul_ok_left h

lemma ok_of_mul_right {t u : HTaylor5} (h : (mul t u).ok = true) : u.ok = true :=
  mul_ok_right h

lemma ok_of_sq {t : HTaylor5} (h : (sq t).ok = true) : t.ok = true :=
  mul_ok_left h

lemma ok_of_cube {t : HTaylor5} (h : (cube t).ok = true) : t.ok = true :=
  mul_ok_right h

lemma ok_of_scaleNat {k : Nat} (hk : k ≠ 0) {t : HTaylor5} (h : (scaleNat k t).ok = true) :
    t.ok = true := by
  have hkb : Nat.beq k 0 = false := by cases k with | zero => contradiction | succ _ => rfl
  unfold scaleNat at h
  simp only [hkb, Bool.false_eq_true, ↓reduceIte] at h
  split_ifs at h with hc
  exact (Bool.and_eq_true _ _ |>.mp hc).1

lemma ok_of_scaleInt {k : Int} (hk : k ≠ 0) {t : HTaylor5} (h : (scaleInt k t).ok = true) :
    t.ok = true := by
  have hna : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk
  unfold scaleInt at h
  split_ifs at h
  · exact ok_of_neg (ok_of_scaleNat hna h)
  · exact ok_of_scaleNat hna h

lemma ok_of_scale {cPos cNeg cRad : Nat} {t : HTaylor5} (h : (scale cPos cNeg cRad t).ok = true) :
    t.ok = true :=
  mul_ok_right h

lemma ok_of_scaleRat {p : Int} {q : Nat} {t : HTaylor5} (h : (scaleRat p q t).ok = true) :
    t.ok = true :=
  mul_ok_right h

lemma ok_of_invOneAdd {ty : HTaylor5} (h : (invOneAdd ty).ok = true) : ty.ok = true := by
  have hdom := invOneAdd_ok_cond h
  simp only [Bool.and_eq_true] at hdom
  exact hdom.1.1

lemma ok_of_invNatAdd {c0 : Nat} {ty : HTaylor5} (h : (invNatAdd c0 ty).ok = true) :
    ty.ok = true := by
  unfold invNatAdd at h
  split_ifs at h with h0 h1
  · exact ok_of_invOneAdd h
  · exact ok_of_scaleRat (ok_of_invOneAdd (ok_of_scaleRat h))

/-- Guarded soundness: `t.ok = true → Sound t r_real f`. Composes across arbitrary expression trees
    with zero manual `.ok` proofs; discharged once at the root from `checkLocalPos5 t cert = true`. -/
def SoundIfOk (t : HTaylor5) (r_real : ℝ) (f : (Fin 5 → ℝ) → ℝ) : Prop :=
  t.ok = true → Sound t r_real f

namespace SoundIfOk

lemma of_sound {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    (h : Sound t r_real f) : SoundIfOk t r_real f := fun _ => h

lemma congr {t : HTaylor5} {r_real : ℝ} {f g : (Fin 5 → ℝ) → ℝ}
    (ht : SoundIfOk t r_real f) (hfg : ∀ x, f x = g x) : SoundIfOk t r_real g := by
  intro hok
  have heq : f = g := funext hfg
  rw [← heq]; exact ht hok

lemma const {cPos cNeg rad0 r : Nat} {r_real c : ℝ}
    (hr0 : 0 ≤ r_real) (hr : r_real ≤ (r : ℝ) / S_REAL)
    (hc : |c - ((cPos : ℝ) - (cNeg : ℝ)) / S_REAL| ≤ (rad0 : ℝ) / S_REAL) :
    SoundIfOk (HTaylor5.const cPos cNeg rad0 r) r_real (fun _ => c) :=
  fun hok => const_sound hr0 hr hc hok

lemma constInt (k : Int) {r : Nat} {r_real : ℝ}
    (hr0 : 0 ≤ r_real) (hr : r_real ≤ (r : ℝ) / S_REAL) :
    SoundIfOk (HTaylor5.constInt k r) r_real (fun _ => (k : ℝ)) :=
  fun hok => constInt_sound k hr0 hr hok

lemma constRat (p : Int) {q r : Nat} {r_real : ℝ}
    (hq : 0 < q) (hr0 : 0 ≤ r_real) (hr : r_real ≤ (r : ℝ) / S_REAL) :
    SoundIfOk (HTaylor5.constRat p q r) r_real (fun _ => (p : ℝ) / (q : ℝ)) :=
  fun hok => constRat_sound p hq hr0 hr hok

lemma var (i : Fin 5) {cPos cNeg rad0 r : Nat} {r_real c : ℝ}
    (hr0 : 0 ≤ r_real) (hr : r_real ≤ (r : ℝ) / S_REAL)
    (hc : |c - ((cPos : ℝ) - (cNeg : ℝ)) / S_REAL| ≤ (rad0 : ℝ) / S_REAL) :
    SoundIfOk (HTaylor5.var i cPos cNeg rad0 r) r_real (fun x => c + x i) :=
  fun hok => var_sound i hr0 hr hc hok

lemma coord (i : Fin 5) {r : Nat} {r_real : ℝ}
    (hr0 : 0 ≤ r_real) (hr : r_real ≤ (r : ℝ) / S_REAL) :
    SoundIfOk (HTaylor5.coord i r) r_real (fun x => x i) :=
  fun _ => coord_sound i hr0 hr

lemma neg {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    (ht : SoundIfOk t r_real f) : SoundIfOk (HTaylor5.neg t) r_real (fun x => -f x) :=
  fun hok => neg_sound (ht (ok_of_neg hok))

lemma add {t u : HTaylor5} {r_real : ℝ} {f g : (Fin 5 → ℝ) → ℝ}
    (ht : SoundIfOk t r_real f) (hu : SoundIfOk u r_real g) :
    SoundIfOk (HTaylor5.add t u) r_real (fun x => f x + g x) :=
  fun hok => add_sound (ht (ok_of_add_left hok)) (hu (ok_of_add_right hok)) hok

lemma sub {t u : HTaylor5} {r_real : ℝ} {f g : (Fin 5 → ℝ) → ℝ}
    (ht : SoundIfOk t r_real f) (hu : SoundIfOk u r_real g) :
    SoundIfOk (HTaylor5.sub t u) r_real (fun x => f x - g x) :=
  fun hok => sub_sound (ht (ok_of_sub_left hok)) (hu (ok_of_sub_right hok)) hok

lemma scaleNat (k : Nat) {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    (ht : SoundIfOk t r_real f) (hk : k ≠ 0 := by decide) :
    SoundIfOk (HTaylor5.scaleNat k t) r_real (fun x => (k : ℝ) * f x) :=
  fun hok => scaleNat_sound k (ht (ok_of_scaleNat hk hok)) hok

lemma scaleInt (k : Int) {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    (ht : SoundIfOk t r_real f) (hk : k ≠ 0 := by decide) :
    SoundIfOk (HTaylor5.scaleInt k t) r_real (fun x => (k : ℝ) * f x) :=
  fun hok => scaleInt_sound k (ht (ok_of_scaleInt hk hok)) hok

lemma scale {cPos cNeg cRad : Nat} {t : HTaylor5} {r_real c : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    (hc : |c - ((cPos : ℝ) - (cNeg : ℝ)) / S_REAL| ≤ (cRad : ℝ) / S_REAL)
    (ht : SoundIfOk t r_real f) :
    SoundIfOk (HTaylor5.scale cPos cNeg cRad t) r_real (fun x => c * f x) :=
  fun hok => scale_sound hc (ht (ok_of_scale hok)) hok

lemma scaleRat (p : Int) {q : Nat} {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    (hq : 0 < q) (ht : SoundIfOk t r_real f) :
    SoundIfOk (HTaylor5.scaleRat p q t) r_real (fun x => ((p : ℝ) / (q : ℝ)) * f x) :=
  fun hok => scaleRat_sound p hq (ht (ok_of_scaleRat hok)) hok

lemma mul {t u : HTaylor5} {r_real : ℝ} {f g : (Fin 5 → ℝ) → ℝ}
    (ht : SoundIfOk t r_real f) (hu : SoundIfOk u r_real g) :
    SoundIfOk (HTaylor5.mul t u) r_real (fun x => f x * g x) :=
  fun hok => mul_sound (ht (ok_of_mul_left hok)) (hu (ok_of_mul_right hok)) hok

lemma sq {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    (ht : SoundIfOk t r_real f) :
    SoundIfOk (HTaylor5.sq t) r_real (fun x => (f x) ^ 2) :=
  fun hok => sq_sound (ht (ok_of_sq hok)) hok

lemma cube {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    (ht : SoundIfOk t r_real f) :
    SoundIfOk (HTaylor5.cube t) r_real (fun x => (f x) ^ 3) :=
  fun hok => cube_sound (ht (ok_of_cube hok)) hok

lemma invOneAdd {ty : HTaylor5} {r_real : ℝ} {y : (Fin 5 → ℝ) → ℝ}
    (hy : SoundIfOk ty r_real y) :
    SoundIfOk (HTaylor5.invOneAdd ty) r_real (fun x => (1 + y x)⁻¹) :=
  fun hok => invOneAdd_sound (hy (ok_of_invOneAdd hok)) hok

lemma invNatAdd {c0 : Nat} {ty : HTaylor5} {r_real : ℝ} {y : (Fin 5 → ℝ) → ℝ}
    (hc0 : 0 < c0) (hy : SoundIfOk ty r_real y) :
    SoundIfOk (HTaylor5.invNatAdd c0 ty) r_real (fun x => ((c0 : ℝ) + y x)⁻¹) :=
  fun hok => invNatAdd_sound hc0 (hy (ok_of_invNatAdd hok)) hok

end SoundIfOk

/-- One-shot local positivity from `SoundIfOk` + quadratic axis vanishing + `checkLocalPos5 = true`. -/
theorem checkLocalPos5_sound_ifOk_of_quad {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    (ht : SoundIfOk t r_real f) (hr : 0 < r_real) (hf0 : f 0 = 0)
    (hquad : ∀ i : Fin 5, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |s| ≤ r_real →
      |f (fun j => if j = i then s else 0)| ≤ C * s ^ 2)
    (cert : LocalPosCert) (hchk : checkLocalPos5 t cert = true) :
    ∀ x : Fin 5 → ℝ, (∀ i, |x i| ≤ r_real) → (∃ i, x i ≠ 0) → 0 < f x :=
  checkLocalPos5_sound_of_quad (ht (ok_of_checkLocalPos5 hchk)) hr hf0 hquad cert hchk

/-- One-shot local positivity from `SoundIfOk` + zero partial derivatives + `checkLocalPos5 = true`. -/
theorem checkLocalPos5_sound_ifOk_of_hasDerivAt {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    (ht : SoundIfOk t r_real f) (hr : 0 < r_real) (hf0 : f 0 = 0)
    (hderiv : ∀ i : Fin 5, HasDerivAt (fun s : ℝ => f (fun j => if j = i then s else 0)) 0 0)
    (cert : LocalPosCert) (hchk : checkLocalPos5 t cert = true) :
    ∀ x : Fin 5 → ℝ, (∀ i, |x i| ≤ r_real) → (∃ i, x i ≠ 0) → 0 < f x :=
  checkLocalPos5_sound_of_hasDerivAt (ht (ok_of_checkLocalPos5 hchk)) hr hf0 hderiv cert hchk

/-! ### End-to-End Pure-Kernel Self-Test (`decide +kernel`)

Exercises EVERY component of the engine in a single pure-kernel check:
- Rational Taylor model via `coord`, `sq`, `add`, `mul`, `scaleNat`, and zero-calculus `invOneAdd`;
- Nontrivial 20×20 SOS cancellation across all three degrees `2, 3, 4` (`(x_0 + 8 x_1^2 + 6 x_2 x_3)^2`);
- Nontrivial box-quartic cancellation (`beta = (1, 1, 0, 0, 0)`);
- Non-diagonal symmetric core `A2` + non-diagonal whitening matrix `W` (exact Cholesky diagonalization);
- Degree-6 residual + geometric `invOneAdd` remainder bounded by `degEps` + `eRem` + `specBound5`.
-/

private def selfTestR : Nat := SCALE / 16

private noncomputable def selfTestFn (x : Fin 5 → ℝ) : ℝ :=
  (x 0 ^ 2 + 4 * x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 0 * x 1) *
    (1 + (x 0 ^ 2 + x 1 ^ 2))⁻¹ +
  (x 0 + 8 * x 1 ^ 2 + 6 * (x 2 * x 3)) ^ 2

private def selfTestModel : HTaylor5 :=
  let x0 := coord 0 selfTestR
  let x1 := coord 1 selfTestR
  let x2 := coord 2 selfTestR
  let x3 := coord 3 selfTestR
  let x4 := coord 4 selfTestR
  let s0 := sq x0
  let s1 := sq x1
  let quad := add (add (add (add (add s0 (scaleNat 4 s1)) (sq x2)) (sq x3)) (sq x4)) (mul x0 x1)
  let inv := invOneAdd (add s0 s1)
  let sosLin := add (add x0 (scaleNat 8 s1)) (scaleNat 6 (mul x2 x3))
  add (mul quad inv) (sq sosLin)

private def selfTestCert : LocalPosCert :=
  { cRows := [[ (S32 : Int), 0, 0, 0, 0,
                0, 0, 0, 0, 0,
                8 * (S32 : Int), 0, 0, 0,
                0, 6 * (S32 : Int), 0,
                0, 0,
                0 ]]
    A2 := fun i j =>
      match i.val, j.val with
      | 0, 0 => (S32 : Int)
      | 0, 1 => (S32 / 2 : Int)
      | 1, 0 => (S32 / 2 : Int)
      | 1, 1 => 4 * (S32 : Int)
      | 2, 2 => (S32 : Int)
      | 3, 3 => (S32 : Int)
      | 4, 4 => (S32 : Int)
      | _, _ => 0
    cNum := S32
    beta := fun i =>
      match i.val with
      | 0 => S32
      | 1 => S32
      | _ => 0
    W := fun i j =>
      match i.val, j.val with
      | 0, 0 => (S32 : Int)
      | 1, 0 => -(S32 / 8 : Int)
      | 1, 1 => (S32 / 2 : Int)
      | 2, 2 => (S32 : Int)
      | 3, 3 => (S32 : Int)
      | 4, 4 => (S32 : Int)
      | _, _ => 0 }

private lemma selfTest_check : checkLocalPos5 selfTestModel selfTestCert = true := by
  decide +kernel

/-- End-to-end self-test: proves strict positivity of a 5-variable rational + cubic/quartic
    function on `[-1/16, 1/16]^5 \ {0}` purely via `decide +kernel`, zero `sorry`, zero extra axioms. -/
theorem selfTest_pos :
    ∀ x : Fin 5 → ℝ, (∀ i, |x i| ≤ (1 : ℝ) / 16) → (∃ i, x i ≠ 0) → 0 < selfTestFn x := by
  have hr0 : (0 : ℝ) ≤ (1 : ℝ) / 16 := by norm_num
  have hr_bd : (1 : ℝ) / 16 ≤ (selfTestR : ℝ) / S_REAL := by
    have hmul : 16 * selfTestR = SCALE := by decide
    have hR : (16 : ℝ) * (selfTestR : ℝ) = S_REAL := by
      rw [← cast_SCALE, ← hmul]; push_cast; rfl
    have hS := ne_of_gt S_REAL_pos
    rw [div_le_div_iff₀ (by norm_num) S_REAL_pos]
    linarith only [hR]
  have hx0 := SoundIfOk.coord 0 hr0 hr_bd
  have hx1 := SoundIfOk.coord 1 hr0 hr_bd
  have hx2 := SoundIfOk.coord 2 hr0 hr_bd
  have hx3 := SoundIfOk.coord 3 hr0 hr_bd
  have hx4 := SoundIfOk.coord 4 hr0 hr_bd
  have hs0 := SoundIfOk.sq hx0
  have hs1 := SoundIfOk.sq hx1
  have hquad := SoundIfOk.add
    (SoundIfOk.add (SoundIfOk.add (SoundIfOk.add (SoundIfOk.add hs0
      (SoundIfOk.scaleNat 4 hs1)) (SoundIfOk.sq hx2)) (SoundIfOk.sq hx3)) (SoundIfOk.sq hx4))
    (SoundIfOk.mul hx0 hx1)
  have hinv := SoundIfOk.invOneAdd (SoundIfOk.add hs0 hs1)
  have hsosLin := SoundIfOk.add (SoundIfOk.add hx0 (SoundIfOk.scaleNat 8 hs1))
    (SoundIfOk.scaleNat 6 (SoundIfOk.mul hx2 hx3))
  have hmodel : SoundIfOk selfTestModel ((1 : ℝ) / 16) selfTestFn := by
    refine SoundIfOk.congr (SoundIfOk.add (SoundIfOk.mul hquad hinv) (SoundIfOk.sq hsosLin)) fun x => ?_
    simp only [selfTestFn]; push_cast; ring
  have hf0 : selfTestFn 0 = 0 := by simp [selfTestFn]
  have hquad_axis : ∀ i : Fin 5, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |s| ≤ (1 : ℝ) / 16 →
      |selfTestFn (fun j => if j = i then s else 0)| ≤ C * s ^ 2 := by
    intro i
    refine ⟨68, by norm_num, fun s hs => ?_⟩
    have hs2 : s ^ 2 ≤ 1 := by
      rw [← sq_abs s]
      have : |s| ≤ 1 := le_trans hs (by norm_num)
      nlinarith [abs_nonneg s]
    have hinv_le : ∀ a : ℝ, 0 ≤ a → (1 + a)⁻¹ ≤ 1 := fun a ha => by
      rw [inv_le_one_iff₀]; right; linarith
    fin_cases i <;> dsimp only [selfTestFn]
    · have h0 : (if (0 : Fin 5) = ⟨0, by decide⟩ then s else 0) = s := rfl
      have h1 : (if (1 : Fin 5) = ⟨0, by decide⟩ then s else 0) = 0 := rfl
      have h2 : (if (2 : Fin 5) = ⟨0, by decide⟩ then s else 0) = 0 := rfl
      have h3 : (if (3 : Fin 5) = ⟨0, by decide⟩ then s else 0) = 0 := rfl
      have h4 : (if (4 : Fin 5) = ⟨0, by decide⟩ then s else 0) = 0 := rfl
      rw [h0, h1, h2, h3, h4]
      have hp : 0 ≤ s ^ 2 * (1 + s ^ 2)⁻¹ + s ^ 2 := by positivity
      have hi := hinv_le (s ^ 2) (sq_nonneg s)
      rw [show s ^ 2 + 4 * 0 ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 + s * 0 = s ^ 2 by ring,
          show 1 + (s ^ 2 + 0 ^ 2) = 1 + s ^ 2 by ring,
          show (s + 8 * 0 ^ 2 + 6 * (0 * 0)) ^ 2 = s ^ 2 by ring, abs_of_nonneg hp]
      nlinarith [sq_nonneg s]
    · have h0 : (if (0 : Fin 5) = ⟨1, by decide⟩ then s else 0) = 0 := rfl
      have h1 : (if (1 : Fin 5) = ⟨1, by decide⟩ then s else 0) = s := rfl
      have h2 : (if (2 : Fin 5) = ⟨1, by decide⟩ then s else 0) = 0 := rfl
      have h3 : (if (3 : Fin 5) = ⟨1, by decide⟩ then s else 0) = 0 := rfl
      have h4 : (if (4 : Fin 5) = ⟨1, by decide⟩ then s else 0) = 0 := rfl
      rw [h0, h1, h2, h3, h4]
      have hp : 0 ≤ 4 * s ^ 2 * (1 + s ^ 2)⁻¹ + 64 * s ^ 4 := by positivity
      have hi := hinv_le (s ^ 2) (sq_nonneg s)
      rw [show 0 ^ 2 + 4 * s ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 * s = 4 * s ^ 2 by ring,
          show 1 + (0 ^ 2 + s ^ 2) = 1 + s ^ 2 by ring,
          show (0 + 8 * s ^ 2 + 6 * (0 * 0)) ^ 2 = 64 * s ^ 4 by ring, abs_of_nonneg hp]
      nlinarith [sq_nonneg s]
    · have h0 : (if (0 : Fin 5) = ⟨2, by decide⟩ then s else 0) = 0 := rfl
      have h1 : (if (1 : Fin 5) = ⟨2, by decide⟩ then s else 0) = 0 := rfl
      have h2 : (if (2 : Fin 5) = ⟨2, by decide⟩ then s else 0) = s := rfl
      have h3 : (if (3 : Fin 5) = ⟨2, by decide⟩ then s else 0) = 0 := rfl
      have h4 : (if (4 : Fin 5) = ⟨2, by decide⟩ then s else 0) = 0 := rfl
      rw [h0, h1, h2, h3, h4]
      have hsimp : (0 ^ 2 + 4 * 0 ^ 2 + s ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 * 0) * (1 + (0 ^ 2 + 0 ^ 2))⁻¹ +
          (0 + 8 * 0 ^ 2 + 6 * (s * 0)) ^ 2 = s ^ 2 := by norm_num
      rw [hsimp, abs_of_nonneg (sq_nonneg s)]; nlinarith [sq_nonneg s]
    · have h0 : (if (0 : Fin 5) = ⟨3, by decide⟩ then s else 0) = 0 := rfl
      have h1 : (if (1 : Fin 5) = ⟨3, by decide⟩ then s else 0) = 0 := rfl
      have h2 : (if (2 : Fin 5) = ⟨3, by decide⟩ then s else 0) = 0 := rfl
      have h3 : (if (3 : Fin 5) = ⟨3, by decide⟩ then s else 0) = s := rfl
      have h4 : (if (4 : Fin 5) = ⟨3, by decide⟩ then s else 0) = 0 := rfl
      rw [h0, h1, h2, h3, h4]
      have hsimp : (0 ^ 2 + 4 * 0 ^ 2 + 0 ^ 2 + s ^ 2 + 0 ^ 2 + 0 * 0) * (1 + (0 ^ 2 + 0 ^ 2))⁻¹ +
          (0 + 8 * 0 ^ 2 + 6 * (0 * s)) ^ 2 = s ^ 2 := by norm_num
      rw [hsimp, abs_of_nonneg (sq_nonneg s)]; nlinarith [sq_nonneg s]
    · have h0 : (if (0 : Fin 5) = ⟨4, by decide⟩ then s else 0) = 0 := rfl
      have h1 : (if (1 : Fin 5) = ⟨4, by decide⟩ then s else 0) = 0 := rfl
      have h2 : (if (2 : Fin 5) = ⟨4, by decide⟩ then s else 0) = 0 := rfl
      have h3 : (if (3 : Fin 5) = ⟨4, by decide⟩ then s else 0) = 0 := rfl
      have h4 : (if (4 : Fin 5) = ⟨4, by decide⟩ then s else 0) = s := rfl
      rw [h0, h1, h2, h3, h4]
      have hsimp : (0 ^ 2 + 4 * 0 ^ 2 + 0 ^ 2 + 0 ^ 2 + s ^ 2 + 0 * 0) * (1 + (0 ^ 2 + 0 ^ 2))⁻¹ +
          (0 + 8 * 0 ^ 2 + 6 * (0 * 0)) ^ 2 = s ^ 2 := by norm_num
      rw [hsimp, abs_of_nonneg (sq_nonneg s)]; nlinarith [sq_nonneg s]
  exact checkLocalPos5_sound_ifOk_of_quad hmodel (by norm_num) hf0 hquad_axis selfTestCert selfTest_check

end Protect4.HTaylor5
