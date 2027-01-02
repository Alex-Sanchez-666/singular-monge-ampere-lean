import P21481.ZeroDirichletNonpos
import P21481.ZeroComparisonProof
import P21481.DirCoercivity
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u ρ : E → ℝ} {D : Set E} {x z p : E} {r R : ℝ}

variable [FiniteDimensional ℝ E]

theorem section_depth_contacts (hu : ZeroBoundaryConvex D u)
    (hout : D ⊆ ball z R) (hx : x ∈ D) {L : ℝ} (hL : 0 < L)
    (hd : u x < -(2*R*L)) : ball (0:E) L ⊆ slopeImage D u D := by
  intro q hq
  have hk := (isBounded_ball.subset hout).isCompact_closure
  obtain ⟨y,hy,hm⟩ := hk.exists_isMinOn ⟨x,subset_closure hx⟩
    (hu.2.1.sub (continuous_const.inner continuous_id).continuousOn :
      ContinuousOn (fun w => u w - ⟪q,w⟫) (closure D))
  have hi : y ∈ interior D := by
    by_contra hn
    have hmin : u y - ⟪q,y⟫ ≤ u x - ⟪q,x⟫ := hm (subset_closure hx)
    have hyz := mem_closedBall.mp (closure_minimal
      (hout.trans ball_subset_closedBall) isClosed_closedBall hy)
    have hxz := mem_ball.mp (hout hx)
    have hdist : ‖y-x‖ ≤ 2*R := by
      rw [← dist_eq_norm]
      linarith [dist_triangle_right y x z]
    have he := (real_inner_le_norm q (y-x)).trans
      (mul_le_mul (mem_ball_zero_iff.mp hq).le hdist (norm_nonneg _) hL.le)
    rw [inner_sub_right] at he
    linarith [hu.2.2 y ⟨hy,hn⟩]
  refine ⟨y,interior_subset hi,?_⟩
  intro w hw
  have h : u y - ⟪q,y⟫ ≤ u w - ⟪q,w⟫ := hm (subset_closure hw)
  rw [inner_sub_right]
  linarith
end P21481
