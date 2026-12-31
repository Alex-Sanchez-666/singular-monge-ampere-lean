import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- The interior compact-body step in the exhaustion argument. -/
def CompactVarianceBound (μ : Measure E) : Prop :=
  ∀ (D A : Set E) (w : E → ℝ≥0∞) (V : E → ℝ) (Z : E → E) (B : E → ℝ≥0∞),
    IsCompact A → Convex ℝ A → (interior A).Nonempty → A ⊆ D →
    IsOpen D → ConvexOn ℝ D V → Measurable w →
    (∀ x ∈ D, 0 < w x ∧ w x ≠ ∞) →
    ConcaveOn ℝ D (fun x => Real.log (w x).toReal) →
    LocallyLipschitzOn D Z →
    (∀ᵐ y ∂(μ.withDensity w).restrict A,
      let J := (fderiv ℝ Z y).toLinearMap
      ∃ (C : E →L[ℝ] E) (L : E →ₗ[ℝ] E),
        SecondExpansion V y (gradient V y) C ∧
        (∀ v ≠ 0, 0 < ⟪C v,v⟫) ∧ (∀ v, L (C v) = v) ∧
        ENNReal.ofReal (Real.exp (-(V y))) *
          ENNReal.ofReal (LinearMap.trace ℝ E (J.comp (L.comp (LinearMap.adjoint J)))) ≤ B y) →
    ∃ a : E, (∫⁻ y in A, ENNReal.ofReal (Real.exp (-(V y))) *
      ENNReal.ofReal (‖Z y - a‖^2) ∂μ.withDensity w) ≤ ∫⁻ y in A, B y ∂μ.withDensity w

end P21481
