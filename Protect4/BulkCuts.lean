import Protect4.TM5Kernel

/-! Score bounds used to discard boxes of four-point configurations.
A box may supply scalar bounds for its longest edge, determinant, and surface area,
or a lower bound for the surface area that still depends on the chart variables. -/

namespace Protect4

/-- The edge with the smallest dot product has the greatest squared length. -/
theorem longest_edges_of_sym5 {a b c d : Vec3}
    (ha : a.normSq = 1) (hb : b.normSq = 1) (hc : c.normSq = 1) (hd : d.normSq = 1)
    (hs : Sym5 ![a, b, c, d]) :
    sqDist a c ≤ sqDist a b ∧ sqDist a d ≤ sqDist a b ∧
    sqDist b c ≤ sqDist a b ∧ sqDist b d ≤ sqDist a b ∧ sqDist c d ≤ sqDist a b := by
  obtain ⟨h₂, h₃, h₁₂, h₁₃, h₂₃, _⟩ := hs
  change a.dot b ≤ a.dot c at h₂
  change a.dot b ≤ a.dot d at h₃
  change a.dot b ≤ b.dot c at h₁₂
  change a.dot b ≤ b.dot d at h₁₃
  change a.dot b ≤ c.dot d at h₂₃
  rw [sqDist_eq_two_sub_twice_dot ha hb, sqDist_eq_two_sub_twice_dot ha hc,
    sqDist_eq_two_sub_twice_dot ha hd, sqDist_eq_two_sub_twice_dot hb hc,
    sqDist_eq_two_sub_twice_dot hb hd, sqDist_eq_two_sub_twice_dot hc hd]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- On the northern chart the longest squared edge is at most two.
Any upper bound for that edge in `[0, 2]` bounds the score, including at coincident vertices. -/
theorem tetScore_le_north_diameter_bound {a b c d : Vec3} {L : ℝ}
    (ha : a.normSq = 1) (hb : b.normSq = 1) (hc : c.normSq = 1) (hd : d.normSq = 1)
    (hs : Sym5 ![a, b, c, d]) (hL : sqDist a b ≤ L) (hL₂ : L ≤ 2) :
    tetScore a b c d ≤ Real.sqrt L / (100 * Real.sqrt (4 - L)) := by
  by_cases hab : a = b
  · subst b
    have hD : tetDet a a c d = 0 := by simp [tetDet, det3]
    rw [tetScore_eq_zero_of_tetDet_eq_zero hD]
    positivity
  obtain ⟨hac, had, hbc, hbd, hcd⟩ := longest_edges_of_sym5 ha hb hc hd hs
  have hk := tetScore_le_sharp_diameter_100 ha hb hc hd (sqDist_pos_of_ne hab)
    (hL.trans hL₂) hac hbc had hbd hcd
  have hroot : Real.sqrt (4 - L) ≤ Real.sqrt (4 - sqDist a b) :=
    Real.sqrt_le_sqrt (sub_le_sub_left hL 4)
  have hden : 0 < 100 * Real.sqrt (4 - L) := by
    have := Real.sqrt_pos.2 (show 0 < 4 - L by linarith)
    positivity
  apply (le_div_iff₀ hden).2
  calc
    tetScore a b c d * (100 * Real.sqrt (4 - L))
        ≤ (100 * Real.sqrt (4 - sqDist a b)) * tetScore a b c d := by
          rw [mul_comm (tetScore a b c d)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot (by norm_num))
            (tetScore_nonneg _ _ _ _)
    _ ≤ Real.sqrt (sqDist a b) := hk
    _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hL

/-- The longest-edge estimate also applies when the total surface area vanishes.
Only a positive lower bound for the chosen squared edge is needed. -/
theorem tetScore_le_area_upper_div_edge_lower {a b c d : Vec3} {edgeLo areaHi : ℝ}
    (hpos : 0 < edgeLo) (hedge : edgeLo ≤ sqDist a b)
    (harea : tetDoubleArea a b c d ≤ areaHi) :
    tetScore a b c d ≤ areaHi / (108 * edgeLo) := by
  calc
    tetScore a b c d ≤ tetDoubleArea a b c d / (108 * sqDist a b) :=
      tetScore_le_area_div_108_edgeSq (hpos.trans_le hedge)
    _ ≤ tetDoubleArea a b c d / (108 * edgeLo) :=
      div_le_div_of_nonneg_left (tetDoubleArea_nonneg ..) (by positivity)
        (mul_le_mul_of_nonneg_left hedge (by norm_num))
    _ ≤ areaHi / (108 * edgeLo) := div_le_div_of_nonneg_right harea (by positivity)

/-- Independent enclosures for squared determinant and area give a scalar score bound. -/
theorem tetScore_le_det_upper_div_area_lower {a b c d : Vec3} {detSqHi n : ℝ}
    (hD : tetDet a b c d ^ 2 ≤ detSqHi) (hn : 0 < n) (hN : n ≤ tetDoubleArea a b c d) :
    tetScore a b c d ≤ detSqHi / n ^ 3 :=
  (TM5.tetScore_le_div_subArea_cube hn hN).trans (div_le_div_of_nonneg_right hD (by positivity))

/-- A positive residual after subtracting the determinant divided by a cubed area minorant. -/
theorem tetScore_lt_of_inverse_area_residual {a b c d : Vec3} {p n : ℝ}
    (hn : 0 < n) (hN : n ≤ tetDoubleArea a b c d)
    (h : 0 < p - tetDet a b c d ^ 2 / n ^ 3) : tetScore a b c d < p :=
  (TM5.tetScore_le_div_subArea_cube hn hN).trans_lt (sub_pos.mp h)

/-- Division-free residual. Its strict positivity itself rules out a zero area minorant. -/
theorem tetScore_lt_of_cubic_area_residual {a b c d : Vec3} {p n : ℝ}
    (hn : 0 ≤ n) (hN : n ≤ tetDoubleArea a b c d)
    (h : 0 < p * n ^ 3 - tetDet a b c d ^ 2) : tetScore a b c d < p := by
  obtain rfl | hn := hn.eq_or_lt
  · simp only [zero_pow (by decide : 3 ≠ 0), mul_zero, zero_sub, neg_pos] at h
    exact (not_lt_of_ge (sq_nonneg _) h).elim
  · exact (TM5.tetScore_le_div_subArea_cube hn hN).trans_lt
      ((div_lt_iff₀ (pow_pos hn 3)).2 (sub_pos.mp h))

end Protect4
