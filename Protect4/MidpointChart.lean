import Protect4.FiveDimChart

/-! The longest-edge coordinates used by scripts/four_point.cpp. -/
namespace Protect4.Midpoint

noncomputable def cosHalf (t : ℝ) := (1 - t^2) / (1 + t^2)
noncomputable def sinHalf (t : ℝ) := 2*t / (1 + t^2)
noncomputable def height (u v : ℝ) := (1-u^2-v^2) / (1+u^2+v^2)

noncomputable def chart (u v t s w : ℝ) : Fin 4 → Vec3 :=
  let x := 2*u / (1+u^2+v^2)
  let y := 2*v / (1+u^2+v^2)
  let k := height u v
  ![⟨x,y,k⟩, ⟨x,y,-k⟩, ⟨cosHalf t,0,sinHalf t⟩,
    ⟨-(cosHalf s) * sinHalf w, cosHalf s * cosHalf w, sinHalf s⟩]

def Longest (p : Fin 4 → Vec3) : Prop :=
  (p 0).dot (p 1) ≤ (p 0).dot (p 2) ∧
  (p 0).dot (p 1) ≤ (p 0).dot (p 3) ∧
  (p 0).dot (p 1) ≤ (p 1).dot (p 2) ∧
  (p 0).dot (p 1) ≤ (p 1).dot (p 3) ∧
  (p 0).dot (p 1) ≤ (p 2).dot (p 3)

def Domain (u v t s w : ℝ) : Prop :=
  u^2+v^2 ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ |s| ≤ t ∧ |w| ≤ 1 ∧
    Longest (chart u v t s w)

private lemma circle {x z : ℝ} (hx : 0 ≤ x) (h : x^2+z^2=1) :
    |z/(1+x)| ≤ 1 ∧ x = cosHalf (z/(1+x)) ∧ z = sinHalf (z/(1+x)) := by
  have hp : 0 < 1+x := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hp, div_le_one hp, abs_le]
    constructor <;> nlinarith
  · unfold cosHalf
    field_simp
    linear_combination (1+x) * h
  · unfold sinHalf
    field_simp
    linear_combination z * h

private lemma bearing {x y d : ℝ} (hy : 0 ≤ y) (hd : 0 ≤ d) (h : x^2+y^2=d^2) :
    ∃ w : ℝ, |w| ≤ 1 ∧ x = -d * sinHalf w ∧ y = d * cosHalf w := by
  rcases hd.eq_or_lt with h0 | hp
  · subst d
    refine ⟨0, by norm_num, ?_, ?_⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y]
  have hunit : (y/d)^2 + (-x/d)^2 = 1 := by field_simp; nlinarith
  obtain ⟨hw, hc, hs⟩ := circle (div_nonneg hy hp.le) hunit
  refine ⟨_, hw, ?_, ?_⟩
  · rw [← hs]; field_simp
  · rw [← hc]; field_simp

private lemma disk {x y k : ℝ} (hk : 0 ≤ k) (h : x^2+y^2+k^2=1) :
    ∃ u v : ℝ, u^2+v^2 ≤ 1 ∧ x = 2*u/(1+u^2+v^2) ∧
      y = 2*v/(1+u^2+v^2) ∧ k = height u v := by
  have hp : 0 < 1+k := by linarith
  refine ⟨x/(1+k), y/(1+k), ?_, ?_, ?_, ?_⟩
  · rw [div_pow, div_pow, ← add_div, div_le_one (by positivity)]
    nlinarith
  · field_simp
    linear_combination x * h
  · field_simp
    linear_combination y * h
  · unfold height
    field_simp
    linear_combination (1+k) * h

private lemma lastTwo {b c X Y e : ℝ} (hb : 0 ≤ b) (hY : 0 ≤ Y)
    (hc : |e| ≤ c) (h₁ : b^2+c^2=1) (h₂ : X^2+Y^2+e^2=1) :
    ∃ t s w : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ |s| ≤ t ∧ |w| ≤ 1 ∧
      b = cosHalf t ∧ c = sinHalf t ∧ X = -(cosHalf s)*sinHalf w ∧
      Y = cosHalf s*cosHalf w ∧ e = sinHalf s := by
  let d := Real.sqrt (X^2+Y^2)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hds : d^2 = X^2+Y^2 := Real.sq_sqrt (by positivity)
  have hd' : b ≤ d := by
    have he := pow_le_pow_left₀ (abs_nonneg e) hc 2
    rw [sq_abs] at he
    nlinarith
  obtain ⟨ht, hbt, hct⟩ := circle hb h₁
  obtain ⟨_, hds', hes⟩ := circle hd (show d^2+e^2=1 by linarith)
  obtain ⟨w, hw, hx, hy⟩ := bearing hY hd hds.symm
  have hc' := (abs_nonneg e).trans hc
  refine ⟨c/(1+b), e/(1+d), w, div_nonneg hc' (by positivity),
    (le_abs_self _).trans ht, ?_, hw, hbt, hct, ?_, ?_, hes⟩
  · rw [abs_div, abs_of_pos (show 0 < 1+d by positivity)]
    exact (div_le_div_of_nonneg_right hc (by positivity : 0 ≤ 1+d)).trans
      (div_le_div_of_nonneg_left hc' (by positivity) (by linarith))
  · rwa [← hds']
  · rwa [← hds']

private lemma axis {a b c d : Vec3}
    (ha : a.normSq = 1) (hb : b.normSq = 1) (hc : c.normSq = 1) (hd : d.normSq = 1)
    (hac : a.dot b ≤ a.dot c) (had : a.dot b ≤ a.dot d)
    (hs : b.dot c + b.dot d ≤ a.dot c + a.dot d) :
    ∃ n : Vec3, n.normSq = 1 ∧ 0 ≤ a.dot n ∧ b.dot n = -a.dot n ∧
      sqDist a b = 4 * (a.dot n)^2 ∧ 0 ≤ c.dot n + d.dot n := by
  by_cases h : a = b
  · subst b
    have collapse (p : Vec3) (hp : p.normSq = 1) (hle : a.dot a ≤ a.dot p) : a = p := by
      by_contra hne
      have hg := sqDist_pos_of_ne hne
      rw [sqDist_eq_two_sub_twice_dot ha hp] at hg
      have haa : a.dot a = 1 := by simpa [Vec3.dot, Vec3.normSq, pow_two] using ha
      linarith
    obtain ⟨n, hn, ho⟩ := exists_unit_orth a
    rw [← collapse c hc hac, ← collapse d hd had]
    exact ⟨n, hn, by simp [ho], by simp [ho], by simp [ho, sqDist, Vec3.normSq],
      by simp [ho]⟩
  let r := Real.sqrt (sqDist a b)
  have hr : 0 < r := Real.sqrt_pos.mpr (sqDist_pos_of_ne h)
  have hr2 : r^2 = sqDist a b := Real.sq_sqrt (sqDist_pos_of_ne h).le
  let n : Vec3 := ⟨(a.x-b.x)/r, (a.y-b.y)/r, (a.z-b.z)/r⟩
  have hn : n.normSq = 1 := by
    dsimp [n, Vec3.normSq]
    field_simp
    simp only [sqDist, Vec3.normSq, sub_x, sub_y, sub_z] at hr2
    nlinarith only [hr2]
  have project (p : Vec3) : p.dot n = (a.dot p - b.dot p)/r := by
    simp only [n, Vec3.dot]; ring
  have haa : a.dot a = 1 := by simpa [Vec3.dot, Vec3.normSq, pow_two] using ha
  have hbb : b.dot b = 1 := by simpa [Vec3.dot, Vec3.normSq, pow_two] using hb
  have hA : a.dot n = r / 2 := by
    rw [project, haa, dot_comm b a]
    rw [sqDist_eq_two_sub_twice_dot ha hb] at hr2
    field_simp
    linarith
  refine ⟨n, hn, by rw [hA]; positivity, ?_, ?_, ?_⟩
  · rw [project, project, hbb, haa, dot_comm b a]; ring
  · rw [hA]; linarith only [hr2]
  · rw [project, project, ← add_div]
    exact div_nonneg (by linarith) hr.le

private lemma ordered (x : Fin 4 → Vec3) (hu : ∀ i, (x i).normSq = 1) :
    ∃ (σ : Equiv.Perm (Fin 4)) (n : Vec3), n.normSq = 1 ∧ Longest (x ∘ σ) ∧
      0 ≤ (x (σ 0)).dot n ∧ (x (σ 1)).dot n = -(x (σ 0)).dot n ∧
      sqDist (x (σ 0)) (x (σ 1)) = 4 * ((x (σ 0)).dot n)^2 ∧
      |(x (σ 3)).dot n| ≤ (x (σ 2)).dot n := by
  obtain ⟨σ,hσ⟩ := exists_perm_sym5 x
  obtain ⟨h02,h03,h12,h13,h23,hs,_⟩ := hσ
  simp only [Function.comp_apply] at h02 h03 h12 h13 h23 hs
  obtain ⟨n,hn,h0,h1,hd,hsum⟩ := axis (hu _) (hu _) (hu _) (hu _) h02 h03 hs
  rcases le_total ((x (σ 3)).dot n) ((x (σ 2)).dot n) with h | h
  · exact ⟨σ,n,hn,⟨h02,h03,h12,h13,h23⟩,h0,h1,hd,abs_le.mpr ⟨by linarith,h⟩⟩
  · let τ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    have e0 : τ 0 = 0 := by decide
    have e1 : τ 1 = 1 := by decide
    have e2 : τ 2 = 3 := by decide
    have e3 : τ 3 = 2 := by decide
    refine ⟨τ.trans σ,n,hn,?_⟩
    simp only [Longest, Function.comp_apply, Equiv.trans_apply, e0, e1, e2, e3]
    rw [dot_comm (x (σ 2)) (x (σ 3))] at h23
    exact ⟨⟨h03,h02,h13,h12,h23⟩,h0,h1,hd,abs_le.mpr ⟨by linarith,h⟩⟩

private lemma asChart (a b c d : Vec3)
    (ha : a.normSq = 1) (hc : c.normSq = 1) (hd : d.normSq = 1)
    (h0 : 0 ≤ a.z) (h1 : b.z = -a.z) (hab : sqDist a b = 4*a.z^2)
    (hcy : c.y = 0) (hcx : 0 ≤ c.x) (hdy : 0 ≤ d.y) (he : |d.z| ≤ c.z) :
    ∃ u v t s w : ℝ, u^2+v^2 ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ |s| ≤ t ∧ |w| ≤ 1 ∧
      ![a,b,c,d] = chart u v t s w := by
  simp only [sqDist, Vec3.normSq, sub_x, sub_y, sub_z, h1] at hab
  have hx : b.x = a.x := by nlinarith only [hab, sq_nonneg (b.y-a.y)]
  have hy : b.y = a.y := by nlinarith only [hab, sq_nonneg (b.x-a.x)]
  obtain ⟨u,v,huv,ha₁,ha₂,ha₃⟩ := disk (x := a.x) (y := a.y) h0 ha
  have hcz : c.x^2+c.z^2=1 := by simpa [Vec3.normSq,hcy] using hc
  obtain ⟨t,s,w,ht,ht',hs,hw,hb,hc',hX,hY,he'⟩ :=
    lastTwo (X := d.x) hcx hdy he hcz hd
  refine ⟨u,v,t,s,w,huv,ht,ht',hs,hw,?_⟩
  change (![⟨a.x,a.y,a.z⟩,⟨b.x,b.y,b.z⟩,⟨c.x,c.y,c.z⟩,⟨d.x,d.y,d.z⟩] : Fin 4 → Vec3) = chart u v t s w
  rw [hx,hy,h1,ha₁,ha₂,ha₃,hcy,hb,hc',hX,hY,he']
  rfl

/-- Completeness of the exact five parameters used in the integer proof. -/
theorem exists_chart (x : Fin 4 → Vec3) (hu : ∀ i, (x i).normSq = 1) :
    ∃ (σ : Equiv.Perm (Fin 4)) (u v t s w : ℝ), Domain u v t s w ∧
      ∀ i j, (x (σ i)).dot (x (σ j)) =
        (chart u v t s w i).dot (chart u v t s w j) := by
  obtain ⟨σ,n,hn,hL,h0,h1,hD,he⟩ := ordered x hu
  obtain ⟨Y,hg,hunit,hz,hcy,hcx,hdy⟩ :=
    exists_polar_frame (x ∘ σ) (fun i => hu (σ i)) n hn
  simp only [Function.comp_apply] at hz hg
  have hd : sqDist (Y 0) (Y 1) = 4*(Y 0).z^2 := by
    rw [sqDist_eq_two_sub_twice_dot (hunit 0) (hunit 1), hg, hz,
      ← sqDist_eq_two_sub_twice_dot (hu _) (hu _)]
    exact hD
  obtain ⟨u,v,t,s,w,huv,ht,ht',hs,hw,hchart⟩ :=
    asChart (Y 0) (Y 1) (Y 2) (Y 3) (hunit _) (hunit _) (hunit _)
      (by rwa [hz]) (by rwa [hz,hz]) hd hcy hcx hdy (by rwa [hz,hz])
  have hY : Y = chart u v t s w := by
    rw [← hchart]; funext i; fin_cases i <;> rfl
  refine ⟨σ,u,v,t,s,w,⟨huv,ht,ht',hs,hw,?_⟩,?_⟩
  · simpa only [Longest, ← hY, hg, Function.comp_apply] using hL
  · intro i j; rw [← hY, hg]

theorem chart_unit (u v t s w : ℝ) (i : Fin 4) :
    (chart u v t s w i).normSq = 1 := by
  have circle_id (a : ℝ) : cosHalf a ^ 2 + sinHalf a ^ 2 = 1 := by
    unfold cosHalf sinHalf
    field_simp
    ring
  fin_cases i
  · dsimp [chart, Vec3.normSq, height]; field_simp; ring
  · dsimp [chart, Vec3.normSq, height]; field_simp; ring
  · simpa [chart, Vec3.normSq] using circle_id t
  · dsimp [chart, Vec3.normSq]
    linear_combination (cosHalf s)^2 * circle_id w + circle_id s

theorem height_nonneg {u v : ℝ} (h : u^2+v^2 ≤ 1) : 0 ≤ height u v :=
  div_nonneg (by linarith) (by positivity)

theorem first_edge (u v t s w : ℝ) :
    sqDist (chart u v t s w 0) (chart u v t s w 1) = 4*(height u v)^2 := by
  simp [chart, sqDist, Vec3.normSq]; ring

end Protect4.Midpoint
