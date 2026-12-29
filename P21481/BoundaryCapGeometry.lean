import P21481.TargetSupport
import P21481.Conjugate
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}

/-- A unit slope of the dual forces ranks above a small target ball
into a cap with quadratic depth. -/
theorem boundary_cap_geometry (hc : ConvexOn ℝ (ball (0:E) 1) u)
    {e y : E} (he : ‖e‖ = 1) (hs : e ∈ slopes univ (dualBall u) y)
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {x z : E}
    (hx : x ∈ ball (0:E) 1) (hz : z ∈ slopes (ball 0 1) u x)
    (hb : z ∈ ball (y+a • e) (a*r)) :
    ‖x-e‖ ≤ 2*r ∧ |⟪e,x-e⟫| ≤ 2*r^2 := by
  have hm := monotone_slopes (mem_univ y) (mem_univ z) hs (dualBall_slope hc hx hz)
  rw [mem_ball,dist_eq_norm] at hb
  rw [mem_ball,dist_zero_right] at hx
  have ht := (real_inner_le_norm (x-e) (z-(y+a • e))).trans
    (mul_le_mul_of_nonneg_left hb.le (norm_nonneg _))
  have hl : 1-⟪x,e⟫ ≤ ‖x-e‖*r := by
    rw [show z-(y+a • e) = z-y-a • e by abel,inner_sub_right,real_inner_smul_right,
      inner_sub_left,inner_sub_left,real_inner_self_eq_norm_sq,he] at ht
    apply le_of_mul_le_mul_left _ ha
    linarith
  have hsq : ‖x-e‖^2 ≤ 2*(1-⟪x,e⟫) := by
    rw [norm_sub_sq_real,he]
    nlinarith [norm_nonneg x]
  have h : ‖x-e‖ ≤ 2*r := by nlinarith
  refine ⟨h,?_⟩
  rw [inner_sub_right,real_inner_self_eq_norm_sq,he,real_inner_comm x e]
  exact abs_le.mpr ⟨by nlinarith,by nlinarith [sq_nonneg ‖x-e‖]⟩
end P21481
