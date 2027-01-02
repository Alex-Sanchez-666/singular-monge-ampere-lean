import P21481.AeSlopeExpansion
import P21481.QuadraticOfSlopes
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ}

/-- Alexandrov's second differentiability theorem in the precise form
used for the projected densities, also valid in the zero-dimensional case. -/
theorem alexandrov_expansion_proved : AlexandrovExpansion μ := by
  intro D u ho hc
  filter_upwards [ae_slope_expansion μ ho hc] with x hx hmem
  obtain ⟨p,A,ha⟩ := hx hmem
  exact ⟨p,second_of_slope_expansion ho hc hmem ha⟩
end P21481
