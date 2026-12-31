import P21481.WeightedVarianceOfSmoothCompact
open Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


/-- Whole-space variance estimate before localization. -/
def SmoothGlobalVariance (μ : Measure E) : Prop :=
  ∀ (U V : E → ℝ) (Z : E → E) (δ : ℝ), 0 < δ →
    ConvexOn ℝ univ U → ConvexOn ℝ univ V →
    ContDiff ℝ (⊤ : ENat) U → ContDiff ℝ (⊤ : ENat) V →
    (∃ K, LipschitzWith K U) → (∃ K, LipschitzWith K V) → (∃ K, LipschitzWith K Z) →
    ∃ a : E, (∫⁻ x, ENNReal.ofReal (compactWeight U V δ x) *
      ENNReal.ofReal (‖Z x - a‖^2) ∂μ) ≤
      ∫⁻ x, jacobianEnergy (compactWeight U V δ x) (fderiv ℝ Z x).toLinearMap
        (shiftedInverse (fderiv ℝ (gradient V) x).toLinearMap δ) ∂μ

end P21481
