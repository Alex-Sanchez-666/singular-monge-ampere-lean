import P21481.WeightedVarianceOfSmoothGlobal
import P21481.GradientHessian
open Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


/-- Scalar whole-space literature input. Carlen, Cordero-Erausquin and Lieb,
Theorem 1.1 at p = 2 with identical tests. We write the unnormalized
inequality, and only require existence of a center (the mean suffices). -/
def ScalarBrascampLieb (μ : Measure E) : Prop :=
  ∀ (F g : E → ℝ) (L : E → E →ₗ[ℝ] E), ContDiff ℝ 2 F →
    (∀ x v, v ≠ 0 → 0 < ⟪fderiv ℝ (gradient F) x v,v⟫) →
    (∀ x v, L x (fderiv ℝ (gradient F) x v) = v) →
    Integrable (fun x => Real.exp (-F x)) μ →
    (∃ K, LipschitzWith K g) → Integrable (fun x => Real.exp (-F x) * g x ^ 2) μ →
    ∃ c : ℝ, (∫⁻ x, ENNReal.ofReal (Real.exp (-F x)) * ENNReal.ofReal ((g x - c)^2) ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (-F x)) *
        ENNReal.ofReal ⟪gradient g x,L x (gradient g x)⟫ ∂μ

end P21481
