import Protect4.TM5Kernel

/-! Exact replay of a dyadic subdivision of a four-point chart.
Each internal node gives a coordinate to bisect. Each leaf gives a hint to a
separate Boolean checker, which must prove the target on the entire leaf box. -/

namespace Protect4.Bulk

open TM5

/-- The two starting boxes for the five chart coordinates, in the order
`u₁, v₁, t₂, u₃, v₃` used by the chart coverage theorem. -/
def rootBox (north : Bool) : Box5 :=
  let tMin := if north then ZERO else NEG_ONE
  ⟨NEG_ONE, ONE, NEG_ONE, ONE, tMin, ONE, NEG_ONE, ONE, tMin, ONE⟩

private lemma coord_bounds {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1) :
    (-1 ≤ x ∧ x ≤ 1) ∧ (-1 ≤ y ∧ y ≤ 1) := by
  constructor <;> constructor <;> nlinarith only [h, sq_nonneg x, sq_nonneg y]

theorem south_mem_root {u v t s w : ℝ} (h : InDomain5S u v t s w) :
    (rootBox false).Mem ![u, v, t, s, w] := by
  obtain ⟨huv, htlo, hthi, hsw, _⟩ := h
  obtain ⟨hu, hv⟩ := coord_bounds huv
  obtain ⟨hs, hw⟩ := coord_bounds hsw
  intro i
  fin_cases i <;>
    simpa [rootBox, Box5.lo, Box5.hi, toReal_neg_one, toReal_one] using
      (by first | exact hu | exact hv | exact And.intro htlo hthi | exact hs | exact hw)

theorem north_mem_root {u v t s w : ℝ} (h : InDomain5N u v t s w) :
    (rootBox true).Mem ![u, v, t, s, w] := by
  obtain ⟨huv, htlo, hthi, hsw, hwlo, _⟩ := h
  obtain ⟨hu, hv⟩ := coord_bounds huv
  obtain ⟨hs, hw⟩ := coord_bounds hsw
  intro i
  fin_cases i <;>
    simpa [rootBox, Box5.lo, Box5.hi, toReal_neg_one, toReal_one, toReal_zero] using
      (by first | exact hu | exact hv | exact And.intro htlo hthi | exact hs |
          exact And.intro hwlo hw.2)

/-- Independent job `i` after splitting all boxes along `axes`, left subtree first. -/
def shardBox : List (Fin 5) → Box5 → Nat → Box5
  | [], B, _ => B
  | ax :: axes, B, i =>
    let n := 2 ^ axes.length
    if i < n then shardBox axes (B.splitHalf ax).1 i
    else shardBox axes (B.splitHalf ax).2 (i - n)

theorem exists_mem_shard (axes : List (Fin 5)) {B : Box5} {x : Fin 5 → ℝ} (hx : B.Mem x) :
    ∃ i < 2 ^ axes.length, (shardBox axes B i).Mem x := by
  induction axes generalizing B with
  | nil => exact ⟨0, by decide, hx⟩
  | cons ax axes ih =>
    rcases B.mem_splitAt ax _ hx with hl | hr
    · obtain ⟨i, hi, hmem⟩ := ih (B := (B.splitHalf ax).1) hl
      refine ⟨i, ?_, ?_⟩
      · simp only [List.length_cons, pow_succ]
        omega
      · simpa [shardBox, hi] using hmem
    · obtain ⟨i, hi, hmem⟩ := ih (B := (B.splitHalf ax).2) hr
      refine ⟨i + 2 ^ axes.length, ?_, ?_⟩
      · simp only [List.length_cons, pow_succ]
        omega
      · simpa [shardBox, Nat.not_lt_of_ge (Nat.le_add_left _ _)] using hmem

/-- Parse a single preorder tree. Bytes 0 through 4 bisect the corresponding
coordinate. All other bytes are passed to `check` as leaf hints.
A successful parse returns the position immediately after the tree. -/
def replay (check : Nat → Box5 → Bool) (bytes : ByteArray) :
    Nat → Box5 → Nat → Option Nat
  | 0, _, _ => none
  | depth + 1, B, i => do
    let op := (← bytes[i]?).toNat
    if h : op < 5 then
      let (left, right) := B.splitHalf ⟨op, h⟩
      let next ← replay check bytes depth left (i + 1)
      replay check bytes depth right next
    else if check op B then some (i + 1) else none

theorem replay_sound {P : (Fin 5 → ℝ) → Prop} {check : Nat → Box5 → Bool}
    (leaf : ∀ tag B, check tag B = true → ∀ x, B.Mem x → P x)
    (bytes : ByteArray) (depth : Nat) {B : Box5} {i next : Nat}
    (h : replay check bytes depth B i = some next) :
    ∀ x, B.Mem x → P x := by
  induction depth generalizing B i next with
  | zero => simp [replay] at h
  | succ depth ih =>
    cases hread : bytes[i]? with
    | none => simp [replay, hread] at h
    | some byte =>
      by_cases hax : byte.toNat < 5
      · let ax : Fin 5 := ⟨byte.toNat, hax⟩
        cases hl : replay check bytes depth (B.splitHalf ax).1 (i + 1) with
        | none =>
            simp [replay, hread, hax, hl, ax] at h
        | some mid =>
            have hr : replay check bytes depth (B.splitHalf ax).2 mid = some next := by
              simpa [replay, hread, hax, ax, hl] using h
            intro x hx
            rcases B.mem_splitAt ax _ hx with hx | hx
            · exact ih hl x hx
            · exact ih hr x hx
      · by_cases hok : check byte.toNat B = true
        · exact leaf _ B hok
        · simp [replay, hread, hax, hok] at h

/-- Check one complete byte stream and reject trailing bytes. -/
def verify (check : Nat → Box5 → Bool) (bytes : ByteArray) (depth : Nat) (B : Box5) : Bool :=
  replay check bytes depth B 0 == some bytes.size

theorem verify_sound {P : (Fin 5 → ℝ) → Prop} {check : Nat → Box5 → Bool}
    (leaf : ∀ tag B, check tag B = true → ∀ x, B.Mem x → P x)
    {bytes : ByteArray} {depth : Nat} {B : Box5} (h : verify check bytes depth B = true) :
    ∀ x, B.Mem x → P x := replay_sound leaf bytes depth (beq_iff_eq.mp h)

end Protect4.Bulk
