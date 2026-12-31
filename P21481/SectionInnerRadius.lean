import P21481.ZeroBoundaryConvex
import P21481.GradientSlope
open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem section_inner_radius {b A : ℝ} (hb : 0 < b) (hA : 0 < A) :
    ∃ c > (0:ℝ), ∀ r > (0:ℝ), ∀ L : E ≃ₗ[ℝ] E,
      (∀ w, (3/4*(A*r^2))*‖L w‖^2 ≤ b*‖w‖^2) →
      ∀ x : E, ∀ y ∈ ball x (c*r), L (y-x) ∈ ball (0:E) (1/2) := by
  let c := Real.sqrt (3*A/(16*b))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  intro r hr L hl x y hy
  rw [mem_ball,dist_eq_norm] at hy
  have he : b*(c*r)^2 = (3/4*(A*r^2))*(1/2)^2 := by
    rw [mul_pow,show c^2 = 3*A/(16*b) from Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have h := (hl (y-x)).trans_lt (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ hy (norm_nonneg _) (by decide : 2 ≠ 0)) hb)
  rw [he] at h
  have h' := lt_of_mul_lt_mul_left h (by positivity)
  rw [mem_ball_zero_iff]
  nlinarith

end P21481
