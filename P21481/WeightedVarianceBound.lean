import P21481.HomogeneousBallOfSoftPosition
import P21481.SoftPositionTest
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped Pointwise
variable [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- The open-domain weighted variance estimate needed from the paper's
Brascamp–Lieb lemma. This is an outstanding proposition. It uses an
unnormalized measure and allows any upper bound for the weighted energy. -/
def WeightedVarianceBound (μ : Measure E) : Prop :=
  ∀ (D : Set E) (w : E → ℝ≥0∞) (V : E → ℝ) (Z : E → E) (B : E → ℝ≥0∞),
    IsOpen D → ConvexOn ℝ D V → Measurable w → (∀ x ∉ D, w x = 0) →
    (∀ x ∈ D, 0 < w x ∧ w x ≠ ∞) →
    ConcaveOn ℝ D (fun x => Real.log (w x).toReal) →
    (∫⁻ x, ENNReal.ofReal (Real.exp (-(V x))) ∂μ.withDensity w) ≠ ∞ →
    (∃ R : ℝ, ∀ x ∈ D, ‖Z x‖ ≤ R) → LocallyLipschitzOn D Z →
    (∀ᵐ y ∂μ.withDensity w,
      let J := (fderiv ℝ Z y).toLinearMap
      ∃ (C : E →L[ℝ] E) (L : E →ₗ[ℝ] E),
        SecondExpansion V y (gradient V y) C ∧
        (∀ v ≠ 0, 0 < ⟪C v,v⟫) ∧ (∀ v, L (C v) = v) ∧
        ENNReal.ofReal (Real.exp (-(V y))) *
          ENNReal.ofReal (LinearMap.trace ℝ E (J.comp (L.comp (LinearMap.adjoint J)))) ≤ B y) →
    ∃ a : E, (∫⁻ y, ENNReal.ofReal (Real.exp (-(V y))) *
      ENNReal.ofReal (‖Z y - a‖^2) ∂μ.withDensity w) ≤ ∫⁻ y, B y ∂μ.withDensity w

end P21481
