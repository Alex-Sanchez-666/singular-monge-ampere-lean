import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem SecondExpansion.local_eq {F V : E → ℝ} {x p : E} {C : E →L[ℝ] E}
    (ha : SecondExpansion V x p C) (h : F =ᶠ[𝓝 x] V) :
    SecondExpansion F x p C := by
  refine ⟨ha.1,?_⟩
  intro ε hε
  have ht : Tendsto (fun v => x + v) (𝓝 (0:E)) (𝓝 x) := by
    simpa only [add_zero] using (show Continuous (fun v : E => x + v) by fun_prop).tendsto 0
  filter_upwards [ht.eventually h,ha.2 ε hε] with v he hv
  rw [show F (x + v) = V (x + v) from he,h.self_of_nhds]
  exact hv

end P21481
