import P21481.RayIntegralMeasurable
import P21481.AxisStretch
import P21481.ScaleMeasure
open MeasureTheory Measure Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def AngularRepresentation (W : Submodule ℝ E) (ρ α : Measure E) : Prop :=
  0 < α univ ∧ α univ ≠ ∞ ∧
  (∀ U : Set E, IsOpen U → (0 < α U ↔ (U ∩ {x : E | x ∈ W ∧ ‖x‖ = 1}).Nonempty)) ∧
  ∀ f : E → ℝ≥0∞, Measurable f →
    (∫⁻ x, f x ∂ρ) = ∫⁻ θ, ∫⁻ r in Ioi (0:ℝ), f (r • θ) ∂volume ∂α
end P21481
