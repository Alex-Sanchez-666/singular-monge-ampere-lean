import P21481.WeightedVarianceOfSmoothGlobal
import P21481.GradientHessian
open Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace P21481


theorem sum_lintegral_le {X ι : Type*} [MeasurableSpace X] (μ : Measure X)
    (s : Finset ι) (G : ι → X → ℝ≥0∞) :
    (∑ i ∈ s, ∫⁻ x, G i x ∂μ) ≤ ∫⁻ x, ∑ i ∈ s, G i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

end P21481
