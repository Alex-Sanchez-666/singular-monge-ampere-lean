import P21481.ChartProjectedMember
import P21481.UniformThinTest
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem moving_real_volume (μ : Measure E) [μ.IsAddHaarMeasure]
    {A : ℕ → NonemptyCompacts E} {K : NonemptyCompacts E}
    (ht : Tendsto A atTop (𝓝 K)) (hc : ∀ n, Convex ℝ (A n : Set E))
    (hz : ∀ n, (0:E) ∈ (A n : Set E)) :
    Tendsto (fun n => μ.real (A n : Set E)) atTop (𝓝 (μ.real (K : Set E))) := by
  obtain ⟨C,hC⟩ := scalar_section_bound _ ht hz
  exact (ENNReal.tendsto_toReal (K.isCompact.measure_lt_top (μ:=μ)).ne).comp
    (moving_body_mass μ ht hc (isCompact_closedBall _ _) hC)

end P21481
