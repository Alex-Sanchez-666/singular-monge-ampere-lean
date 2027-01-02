import P21481.EntireInverseSelector
import P21481.EntireMassOfInverse
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ}

theorem entire_alexandrov_measure_proved : EntireAlexandrovMeasure μ := by
  intro u hu
  obtain ⟨g,hg,hi⟩ := entire_inverse_selector μ hu
  exact entire_mass_of_inverse μ hu hg hi
end P21481
