import P21481.SectionInteriorRank
import P21481.Graph
open Set Metric Filter Topology TopologicalSpace
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem section_rank_bound {u : E → ℝ} (h0 : u 0 = 0) {x y : E} {v r : ℝ}
    (hv : 0 < v) (hr : 0 < r) (hb : closedBall y r ⊆ sectionAt univ u v)
    (hs : y ∈ slopes univ u x) : ‖x‖ ≤ v / r := by
  have ha := hs 0 (mem_univ _)
  rw [zero_sub,inner_neg_right,h0] at ha
  refine slope_norm_le_osc_div (u := fun z => ⟪z,x⟫) hr hv.le hb ?_ ?_
  · intro z hz
    linarith [hb hz x (mem_univ _)]
  intro z _
  rw [inner_sub_right,real_inner_comm z x,real_inner_comm y x]
  linarith

end P21481
