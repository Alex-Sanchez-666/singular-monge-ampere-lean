import P21481.HomogeneousBallOfSoftPosition
import P21481.SoftPositionTest
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E]

open scoped Pointwise

noncomputable def clipCenter (R : ℝ) (a : E) := if ‖a‖ ≤ 2 * R then a else 0

theorem clipCenter_mem {R : ℝ} (hr : 0 ≤ R) (a : E) :
    clipCenter R a ∈ closedBall (0:E) (2*R) := by
  rw [mem_closedBall,dist_zero_right]
  unfold clipCenter
  split
  · assumption
  · rw [norm_zero]; positivity

theorem clipCenter_le {R : ℝ} {x : E} (hx : ‖x‖ ≤ R) (a : E) :
    ‖x - clipCenter R a‖^2 ≤ ‖x-a‖^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  unfold clipCenter
  split
  · exact le_rfl
  · rw [sub_zero]
    have h := norm_sub_norm_le a x
    rw [norm_sub_rev a x] at h
    linarith

end P21481
