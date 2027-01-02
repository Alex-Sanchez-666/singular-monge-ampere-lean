import P21481.SchauderUnit
open Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {H : E → F} {x y : E} {B J M : ℝ}

/-- At a maximum of the distance-weighted norm the unweighted norm
is controlled on the ball of half the remaining radius. -/
theorem schauder_weighted_peak [ProperSpace E]
    (hc : ContinuousOn H (closedBall 0 (7/8))) :
    ∃ x ∈ closedBall (0:E) (7/8),
      (∀ y ∈ closedBall (0:E) (3/4), ‖H y‖ ≤ 64 * (7/8 - ‖x‖)^2 * ‖H x‖) ∧
      ∀ z ∈ closedBall x ((7/8 - ‖x‖)/2), ‖H z‖ ≤ 4 * ‖H x‖ := by
  let D := closedBall (0:E) (7/8)
  have hd : ContinuousOn (fun x => (7/8 - ‖x‖)^2 * ‖H x‖) D :=
    ((continuousOn_const.sub continuousOn_id.norm).pow 2).mul hc.norm
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall (0:E) (7/8)).exists_isMaxOn
    ⟨0,mem_closedBall_self (by norm_num)⟩ hd
  have h0 := mem_closedBall_zero_iff.mp hx
  refine ⟨x,hx,?_,?_⟩
  · intro y hy
    have hy' := mem_closedBall_zero_iff.mp hy
    have h : (7/8 - ‖y‖)^2 * ‖H y‖ ≤ (7/8 - ‖x‖)^2 * ‖H x‖ :=
      hm (mem_closedBall_zero_iff.mpr (by linarith))
    have h1 : (1/8:ℝ)^2 ≤ (7/8 - ‖y‖)^2 := by
      gcongr
      linarith
    linarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg (H y))]
  intro z hz
  have hz' := mem_closedBall.mp hz
  have hdist := dist_triangle z x 0
  rw [dist_zero_right,dist_zero_right] at hdist
  rcases h0.eq_or_lt with he|hl
  · have : z = x := dist_le_zero.mp (by linarith)
    subst z
    linarith [norm_nonneg (H x)]
  have h : (7/8 - ‖z‖)^2 * ‖H z‖ ≤ (7/8 - ‖x‖)^2 * ‖H x‖ :=
    hm (mem_closedBall_zero_iff.mpr (by linarith))
  have h1 : ((7/8 - ‖x‖)/2)^2 ≤ (7/8 - ‖z‖)^2 := by
    gcongr; linarith
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (sub_pos.mpr hl))
  linarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg (H z))]
end P21481
