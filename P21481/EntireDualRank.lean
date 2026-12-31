import P21481.EntireDual
import P21481.GradientSlope
import P21481.Restriction
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : E → ℝ} {v : ℝ}

theorem entireDual_rank [FiniteDimensional ℝ E] {x y : E}
    (hy : y ∈ interior (sectionAt univ u v)) (hd : DifferentiableAt ℝ (entireDual u) y)
    (hx : y ∈ slopes univ u x) : gradient (entireDual u) y = x := by
  apply gradient_eq_slope isOpen_interior hy hd
  intro z hz
  have h := entireDual_lower (interior_subset hz) x
  rw [entireDual_eq hx,inner_sub_right,real_inner_comm z x,real_inner_comm y x]
  linarith

end P21481
