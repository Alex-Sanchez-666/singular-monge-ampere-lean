import P21481.PlaneEnvelope
import P21481.PlaneQGrowth
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}

theorem plane_midpoint_comparison (h : PlaneCoordinates U X Y T) (p y : ℝ) :
    2*U (T p y/2,0) ≤ |p| * |T p y| + U (0,y) + U (0,-y) := by
  have h1 := h.support (T p y/2) 0 (T p y) y
  have h2 := h.support (T p y/2) 0 0 (-y)
  have h3 := h.support (T p y) y 0 y
  rw [h.inverse] at h3
  have h4 := le_abs_self (p*T p y)
  rw [abs_mul] at h4
  linarith only [h1,h2,h3,h4]

theorem plane_maximizer_growth (h : PlaneCoordinates U X Y T)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hl : ∀ x : ℝ, |x| * Real.sqrt |x| ≤ A*(1+2*U (x/2,0)))
    (hu : ∀ y : ℝ, U (0,y) + U (0,-y) ≤ B*(1+y^2)) :
    ∃ K ≥ (0:ℝ), ∀ p y, |T p y| ≤ K*(1+|p|+|y|)^2 := by
  let D := A*(1+B)
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨1+D^2,by positivity,?_⟩
  intro p y
  let t := |T p y|
  let L := 1+|p|+|y|
  have ht : 0 ≤ t := abs_nonneg _
  have hL : 0 ≤ L := by unfold L; positivity
  change t ≤ (1+D^2)*L^2
  have hy : 1+y^2 ≤ L^2 := by
    have hh : 1+|y| ≤ L := by unfold L; linarith [abs_nonneg p]
    exact (show 1+y^2 ≤ (1+|y|)^2 by nlinarith [abs_nonneg y,sq_abs y]).trans
      (pow_le_pow_left₀ (by positivity) hh 2)
  have hh : L^2 ≤ (1+D^2)*L^2 := by nlinarith [sq_nonneg (D*L)]
  by_cases hx : t ≤ 1+y^2
  · exact hx.trans (hy.trans hh)
  have ht' : 0 < t := by nlinarith [sq_nonneg y]
  have he : 1+2*U (T p y/2,0) ≤ t*((1+B)*L) := by
    have h1 : (1+B)+|p| ≤ (1+B)*L := by
      unfold L
      nlinarith [abs_nonneg y,mul_nonneg hb (abs_nonneg p),mul_nonneg hb (abs_nonneg y)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 ht)
    have h2 := plane_midpoint_comparison h p y
    change 2*U (T p y/2,0) ≤ |p| * t + U (0,y) + U (0,-y) at h2
    linarith only [h2,hu y,mul_le_mul_of_nonneg_left (le_of_not_ge hx) hb,
      show 1 ≤ t by nlinarith [sq_nonneg y]]
  have hs : Real.sqrt t ≤ D*L := by
    apply (mul_le_mul_iff_right₀ ht').mp
    exact ((hl (T p y)).trans (mul_le_mul_of_nonneg_left he ha)).trans_eq (by unfold D; ring)
  have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg t) hs 2
  rw [Real.sq_sqrt ht,mul_pow] at hpow
  exact hpow.trans (by nlinarith [sq_nonneg L])

theorem plane_horizontal_growth {K : ℝ} (hk : 0 ≤ K)
    (ht : ∀ p y, |T p y| ≤ K*(1+|p|+|y|)^2) : PlaneHorizontalGrowth T := by
  intro b hb
  refine ⟨K*(1+b)^2,by positivity,?_⟩
  intro p y hy
  rw [mul_assoc,← mul_pow]
  exact (ht p y).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by nlinarith [mul_nonneg hb.le (abs_nonneg p)]) 2) hk)

end
end P21481
