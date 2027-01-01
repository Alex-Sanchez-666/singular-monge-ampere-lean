import P21481.PlaneCoordinates
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


theorem plane_axis_upper {D : ℝ} (hd : 0 ≤ D) (h0 : U (0,0) = 0)
    (hs : ∀ x y u v, U (x,y) + X (x,y)*(u-x) + Y (x,y)*(v-y) ≤ U (u,v))
    (hv : ∀ x y : ℝ, |Y (x,y)|^8 ≤ D*(1+|x|+|y|)) (y : ℝ) :
    U (0,y)+U (0,-y) ≤ 4*(1+D)*(1+y^2) := by
  have h (t : ℝ) : U (0,t) ≤ 2*(1+D)*(1+t^2) := by
    have h1 := hs 0 t 0 0
    rw [h0] at h1
    have h2 := hv 0 t
    rw [abs_zero,add_zero] at h2
    have h3 : |Y (0,t)| ≤ (1+D)*(1+|t|) := by
      by_cases hl : |Y (0,t)| ≤ 1
      · nlinarith [abs_nonneg t]
      have h4 := pow_le_pow_right₀ ((not_le.mp hl).le) (show 1 ≤ 8 by decide)
      rw [pow_one] at h4
      linarith [abs_nonneg t]
    have h5 := le_abs_self (Y (0,t)*t)
    rw [abs_mul] at h5
    have h6 : (1+|t|)*|t| ≤ 2*(1+t^2) := by
      nlinarith [sq_abs t,sq_nonneg (|t|-1)]
    linarith only [h1,h5,mul_le_mul_of_nonneg_right h3 (abs_nonneg t),
      mul_le_mul_of_nonneg_left h6 (show 0 ≤ 1+D by positivity)]
  have hn := h (-y)
  rw [neg_sq] at hn
  linarith [h y]

end
end P21481
