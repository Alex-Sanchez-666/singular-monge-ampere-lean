import P21481.ScalarSectionRadius
import P21481.BodyGainLimit
import P21481.JointLocalLimit
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gain_le_potential {u : E → ℝ} {K : NonemptyCompacts E} {v : ℝ}
    (hk : (K:Set E) = sectionAt univ u v) (x : E) :
    bodyGain K x 0 ≤ u x + v := by
  obtain ⟨z,hz,he⟩ := (bodyGain_greatest K x 0).1
  rw [hk] at hz
  change ⟪z,x⟫ - 0 = _ at he
  linarith [hz x (mem_univ _)]

theorem gain_ball_bound {K : NonemptyCompacts E} {r : ℝ}
    (hk : (K:Set E) = closedBall 0 r) (x : E) :
    bodyGain K x 0 ≤ r * ‖x‖ := by
  obtain ⟨z,hz,he⟩ := (bodyGain_greatest K x 0).1
  rw [hk,mem_closedBall_zero_iff] at hz
  change ⟪z,x⟫ - 0 = _ at he
  rw [← he,sub_zero]
  exact (real_inner_le_norm z x).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))

end P21481
