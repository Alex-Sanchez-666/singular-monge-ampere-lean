import P21481.ReplacementLemma
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem hessian_tangent_error {x : E} {r B : ℝ} (hr : 0 < r) (hb : 0 ≤ B)
    {f : E → ℝ} (hd : ∀ y ∈ ball x r, ContDiffAt ℝ 2 f y)
    (hh : ∀ y ∈ ball x r, ‖fderiv ℝ (gradient f) y‖ ≤ B)
    (y : E) (hy : y ∈ ball x r) :
    |f y - f x - ⟪gradient f x,y-x⟫| ≤ B*r^2 := by
  have hx : x ∈ ball x r := mem_ball_self hr
  have hg (w : E) (hw : w ∈ ball x r) : ‖fderiv ℝ f w - fderiv ℝ f x‖ ≤ B*r := by
    rw [← toDual_gradient,← toDual_gradient,← map_sub,LinearIsometryEquiv.norm_map]
    exact ((convex_ball x r).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (gradient_c_one (hd z hz)).differentiableAt one_ne_zero) hh hx hw).trans
        (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (mem_ball.mp hw).le) hb)
  have h := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (hd z hz).differentiableAt (by norm_num)) hg hx hy
  rw [inner_gradient_left,pow_two,← mul_assoc,← Real.norm_eq_abs]
  exact h.trans (mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (mem_ball.mp hy).le)
    (mul_nonneg hb hr.le))

end P21481
