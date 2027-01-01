import P21481.UniformDeterminantGrowth
import P21481.UniformLongGrowth
import P21481.LateAxisEntry
import P21481.ChartProjectedMember
import P21481.UniformThinTest
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem split_height (d k : ℕ) (B C : ℝ) :
    ∃ H > (1:ℝ), 2 * (C * B^(d-1)) * B ≤ H^((k:ℝ)+1)⁻¹/8 := by
  obtain ⟨H,hH,h⟩ := ((eventually_gt_atTop (1:ℝ)).and
    ((tendsto_rpow_atTop (by positivity : 0 < ((k:ℝ)+1)⁻¹)).eventually
      (eventually_ge_atTop (2 * (C * B^(d-1)) * B * 8)))).exists
  exact ⟨H,hH,(le_div_iff₀ (by norm_num : (0:ℝ) < 8)).mpr h⟩

end P21481
