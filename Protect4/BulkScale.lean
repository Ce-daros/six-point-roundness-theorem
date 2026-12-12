import Protect4.BulkModel
import Protect4.ChartCertificateExpressions

/-! The entries of the five unweighted squares may exceed the range of a
Taylor coefficient. Keep a binary exponent alongside the model until the
small positive SOS weight is applied. -/

namespace Protect4.Bulk
open TM5 ChartCertificate

variable {M : Type} [Backend M]

structure Scaled (M : Type) where
  expo : Nat
  mantissa : M

namespace Scaled

def Mem (v : Scaled M) (f : Scalar) : Prop :=
  Backend.Mem v.mantissa (fun z => f z / (2 : ℝ) ^ v.expo)

@[inline] def ofRaw (v : M) : Scaled M := ⟨0, v⟩

theorem ofRaw_sound {v : M} {f : Scalar} (h : Backend.Mem v f) : (ofRaw v).Mem f := by
  simpa only [Mem, ofRaw, pow_zero, div_one] using h

@[inline] def timesTwo (v : M) : M := Backend.scale (BIAS + 2 * SCALE) v

theorem timesTwo_sound {v : M} {f : Scalar} (h : Backend.Mem v f) :
    Backend.Mem (timesTwo v) (fun z => 2 * f z) := by
  have h2 : toReal (BIAS + 2 * SCALE) = 2 := by norm_num [toReal, BIAS, SCALE]
  simpa only [h2] using Backend.scale_sound (BIAS + 2 * SCALE) h

def grow : Nat → M → M
  | 0, v => v
  | n + 1, v => timesTwo (grow n v)

theorem grow_sound (n : Nat) {v : M} {f : Scalar} (h : Backend.Mem v f) :
    Backend.Mem (grow n v) (fun z => (2 : ℝ) ^ n * f z) := by
  induction n with
  | zero => simpa only [pow_zero, one_mul] using h
  | succ n ih =>
    have hh := timesTwo_sound ih
    convert hh using 1
    funext z; ring

def raw (v : Scaled M) := grow v.expo v.mantissa

theorem raw_sound {v : Scaled M} {f : Scalar} (h : v.Mem f) : Backend.Mem v.raw f := by
  have hh := grow_sound v.expo h
  convert hh using 1
  funext z; dsimp; field_simp

/-- Exact inverse power of two when the exponent difference fits the 50-bit grid.
Beyond that grid the interval backend returns its unbounded sentinel. -/
def align (v : Scaled M) (e : Nat) : M :=
  if e == v.expo then v.mantissa
  else if e - v.expo ≤ 50 then Backend.scale (BIAS + 2 ^ (50 - (e - v.expo))) v.mantissa
  else Backend.fromIv MIv.top

private theorem invPow_code (k : Nat) (hk : k ≤ 50) :
    toReal (BIAS + 2 ^ (50 - k)) = 1 / (2 : ℝ) ^ k := by
  rw [toReal_bias_add, radReal, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_eq_div_iff (by norm_num [SCALE]) (by positivity)]
  rw [← pow_add, Nat.sub_add_cancel hk]
  norm_num [SCALE]

theorem align_sound {v : Scaled M} {f : Scalar} (h : v.Mem f) {e : Nat} (he : v.expo ≤ e) :
    Backend.Mem (align v e) (fun z => f z / (2 : ℝ) ^ e) := by
  unfold align
  split
  · rename_i hEq
    rw [beq_iff_eq.mp hEq]
    exact h
  split
  · rename_i hGrid
    have hh := Backend.scale_sound (BIAS + 2 ^ (50 - (e - v.expo))) h
    rw [invPow_code _ hGrid] at hh
    convert hh using 1
    funext z
    dsimp
    have hp : (2 : ℝ) ^ (e - v.expo) * 2 ^ v.expo = 2 ^ e := by
      rw [← pow_add, Nat.sub_add_cancel he]
    rw [← hp]; ring
  · exact Backend.fromIv_sound (fun _ _ => MIv.top_sound _)

def add (a b : Scaled M) : Scaled M :=
  let e := max a.expo b.expo
  ⟨e, Backend.add (align a e) (align b e)⟩

theorem add_sound {a b : Scaled M} {f g : Scalar} (ha : a.Mem f) (hb : b.Mem g) :
    (a.add b).Mem (fun z => f z + g z) := by
  simpa only [Mem, add, add_div] using
    (Backend.add_sound (align_sound ha (le_max_left _ b.expo)) (align_sound hb (le_max_right a.expo _)))

def sub (a b : Scaled M) : Scaled M :=
  let e := max a.expo b.expo
  ⟨e, Backend.sub (align a e) (align b e)⟩

theorem sub_sound {a b : Scaled M} {f g : Scalar} (ha : a.Mem f) (hb : b.Mem g) :
    (a.sub b).Mem (fun z => f z - g z) := by
  simpa only [Mem, sub, sub_div] using
    (Backend.sub_sound (align_sound ha (le_max_left _ b.expo)) (align_sound hb (le_max_right a.expo _)))

def neg (a : Scaled M) : Scaled M := ⟨a.expo, Backend.neg a.mantissa⟩

theorem neg_sound {a : Scaled M} {f : Scalar} (ha : a.Mem f) : a.neg.Mem (fun z => -f z) := by
  simpa only [Mem, neg, neg_div] using Backend.neg_sound ha

def mul (a b : Scaled M) : Scaled M := ⟨a.expo + b.expo, Backend.mul a.mantissa b.mantissa⟩

theorem mul_sound {a b : Scaled M} {f g : Scalar} (ha : a.Mem f) (hb : b.Mem g) :
    (a.mul b).Mem (fun z => f z * g z) := by
  simpa only [Mem, mul, pow_add, div_mul_div_comm] using Backend.mul_sound ha hb

def sq (a : Scaled M) : Scaled M := ⟨2 * a.expo, Backend.sq a.mantissa⟩

theorem sq_sound {a : Scaled M} {f : Scalar} (ha : a.Mem f) :
    a.sq.Mem (fun z => f z ^ 2) := by
  simpa only [Mem, sq, Nat.mul_comm 2 a.expo, pow_mul, div_pow] using Backend.sq_sound ha

def intExpo (n : Int) : Nat := if n.natAbs ≤ 4 then 0 else 7

def fixedCode (n : Int) : Nat := (n * (2 : Int) ^ (50 - intExpo n) + (BIAS : Int)).toNat

private lemma expo_le (n : Int) : intExpo n ≤ 50 := by unfold intExpo; split <;> decide

private theorem fixedCode_val (n : Int) (h : -16384 ≤ n) :
    toReal (fixedCode n) = (n : ℝ) / 2 ^ intExpo n := by
  have hpos : 0 ≤ n * (2 : Int) ^ (50 - intExpo n) + (BIAS : Int) := by
    unfold intExpo; split <;> norm_num [BIAS] <;> omega
  have hc : (((n * (2 : Int) ^ (50 - intExpo n) + (BIAS : Int)).toNat : Nat) : ℝ) =
      (n : ℝ) * 2 ^ (50 - intExpo n) + (BIAS : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hpos
  unfold fixedCode toReal
  rw [hc, add_sub_cancel_right]
  unfold intExpo; split <;> norm_num [SCALE] <;> ring

def integer (n : Int) : Scaled M :=
  ⟨intExpo n, if -16384 ≤ n then Backend.const (fixedCode n) else Backend.fromIv MIv.top⟩

theorem integer_sound (n : Int) : (integer n : Scaled M).Mem (fun _ => (n : ℝ)) := by
  unfold integer Mem
  dsimp only
  split
  · rename_i h
    simpa only [fixedCode_val n h] using (Backend.const_sound (M := M) (fixedCode n))
  · exact Backend.fromIv_sound (fun _ _ => MIv.top_sound _)

def scaleInt (n : Int) (a : Scaled M) : Scaled M :=
  ⟨intExpo n + a.expo, if -16384 ≤ n then Backend.scale (fixedCode n) a.mantissa
                       else Backend.fromIv MIv.top⟩

theorem scaleInt_sound (n : Int) {a : Scaled M} {f : Scalar} (h : a.Mem f) :
    (scaleInt n a).Mem (fun z => (n : ℝ) * f z) := by
  unfold scaleInt Mem
  dsimp only
  split
  · rename_i hn
    simpa only [fixedCode_val n hn, pow_add, div_mul_div_comm] using
      (Backend.scale_sound (fixedCode n) h)
  · exact Backend.fromIv_sound (fun _ _ => MIv.top_sound _)

def inv (v : Scaled M) : Scaled M := ofRaw (Backend.inv v.raw)

theorem inv_sound {v : Scaled M} {f : Scalar} (h : v.Mem f) :
    v.inv.Mem (fun z => (f z)⁻¹) :=
  ofRaw_sound (Backend.inv_sound (raw_sound h))

/-- Multiply an interval by an exact power of two before applying its small
SOS weight to the mantissa. This avoids cancellation of the weight at the fixed-point scale. -/
def doubleIv : Nat → MIv → MIv
  | 0, I => I
  | n + 1, I => let J := doubleIv n I; J.add J

theorem doubleIv_sound (e : Nat) {I : MIv} {x : ℝ} (h : I.Mem x) :
    (doubleIv e I).Mem (2 ^ e * x) := by
  induction e with
  | zero => simpa [doubleIv] using h
  | succ e ih =>
    convert MIv.add_sound ih ih using 1
    ring

def applyWeight (I : MIv) (v : Scaled M) : Scaled M :=
  ofRaw (Backend.mul (Backend.fromIv (doubleIv v.expo I)) v.mantissa)

theorem applyWeight_sound {I : MIv} {c : ℝ} (hc : I.Mem c) {v : Scaled M} {f : Scalar}
    (h : v.Mem f) : (applyWeight I v).Mem (fun z => c * f z) := by
  apply ofRaw_sound
  have hweight : Backend.Mem (M := M) (Backend.fromIv (doubleIv v.expo I))
      (fun _ => 2 ^ v.expo * c) := Backend.fromIv_sound (fun _ _ => doubleIv_sound _ hc)
  convert Backend.mul_sound hweight h using 1
  funext z
  dsimp
  field_simp

end Scaled
end Protect4.Bulk
