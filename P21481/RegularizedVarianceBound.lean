import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- Compact estimate with a positive quadratic perturbation of the potential. -/
def RegularizedVarianceBound (μ : Measure E) : Prop :=
  ∀ (A : Set E) (U V : E → ℝ) (Z : E → E) (B : E → ℝ≥0∞) (δ : ℝ), 0 < δ →
    IsCompact A → Convex ℝ A → (interior A).Nonempty →
    ConvexOn ℝ univ U → ConvexOn ℝ univ V →
    (∃ L, LipschitzWith L U) → (∃ L, LipschitzWith L V) →
    (∃ L, LipschitzWith L Z) →
    (∀ᵐ y ∂(μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-U x)))).restrict A,
      let J := (fderiv ℝ Z y).toLinearMap
      ∃ (C : E →L[ℝ] E) (L : E →ₗ[ℝ] E),
        SecondExpansion V y (gradient V y) C ∧
        (∀ v, 0 ≤ ⟪C v,v⟫) ∧ (∀ v, L (C v + δ • v) = v) ∧
        ENNReal.ofReal (Real.exp (-(V y + δ * ‖y‖^2 / 2))) *
          ENNReal.ofReal (LinearMap.trace ℝ E (J.comp (L.comp (LinearMap.adjoint J)))) ≤ B y) →
    ∃ a : E, (∫⁻ y in A, ENNReal.ofReal (Real.exp (-(V y + δ * ‖y‖^2 / 2))) *
      ENNReal.ofReal (‖Z y - a‖^2) ∂μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-U x)))) ≤ ∫⁻ y in A, B y ∂μ.withDensity (fun x => ENNReal.ofReal (Real.exp (-U x)))

end P21481
