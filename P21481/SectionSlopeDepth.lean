import P21481.ZeroDirichletNonpos
import P21481.ZeroComparisonProof
import P21481.DirCoercivity
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u ρ : E → ℝ} {D : Set E} {x z p : E} {r R : ℝ}

theorem section_slope_depth (hn : ∀ y ∈ D, u y ≤ 0)
    (hr : 0 < r) (hi : closedBall x r ⊆ D) (hp : p ∈ slopes D u x) :
    r * ‖p‖ ≤ -u x := by
  by_cases h : p = 0
  · simpa [h] using hn x (hi (mem_closedBall_self hr.le))
  have hpos := norm_pos_iff.mpr h
  let y := (r / ‖p‖) • p + x
  have hy : y ∈ D := by
    apply hi
    rw [mem_closedBall,dist_eq_norm,show y-x = (r / ‖p‖) • p from add_sub_cancel_right _ _,
      norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hpos.ne']
  have he := hp y hy
  rw [show y-x = (r / ‖p‖) • p from add_sub_cancel_right _ _,real_inner_smul_right,
    real_inner_self_eq_norm_sq, sq, ← mul_assoc, div_mul_cancel₀ _ hpos.ne'] at he
  linarith [hn y hy]

theorem section_nearby_depth (hc : ConvexOn ℝ D u) (hn : ∀ y ∈ D, u y ≤ 0)
    (hi : ball x r ⊆ D) {y : E} (hy : y ∈ ball x r) : 2*u x ≤ u y := by
  have hw : x + (x-y) ∈ D := by
    apply hi
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,← dist_eq_norm,dist_comm]
    exact mem_ball.mp hy
  have he := hc.2 (hi hy) hw (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  rw [show (1/2:ℝ) • y + (1/2:ℝ) • (x+(x-y)) = x by module,smul_eq_mul,smul_eq_mul] at he
  linarith [hn _ hw]
end P21481
