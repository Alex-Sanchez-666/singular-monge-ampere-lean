import P21481.ScalarBLProof
import P21481.VectorVarianceLemma
import P21481.ProjectionEnergy
import P21481.AeDiffTest
import P21481.InverseZeroNonneg
import P21481.VarianceLemma
import P21481.AeDiffConvexInterior
open Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The variance estimate for a rectangular Jacobian, including trivial spaces. -/
theorem vector_variance_lemma_variance
    {D : Set E} {w : E → ℝ≥0∞} {V : E → ℝ} {Z : E → F}
    (ho : IsOpen D) (hv : ConvexOn ℝ D V) (hw : Measurable w)
    (hz : ∀ x ∉ D, w x = 0) (hpos : ∀ x ∈ D, 0 < w x ∧ w x ≠ ∞)
    (hl : ConcaveOn ℝ D (fun x => Real.log (w x).toReal))
    (hb : ∃ R : ℝ, ∀ x ∈ D, ‖Z x‖ ≤ R) (ht : LocallyLipschitzOn D Z)
    (H : E → E →L[ℝ] E)
    (he : ∀ᵐ x ∂μ.restrict D, SecondExpansion V x (gradient V x) (H x) ∧
      ∀ v ≠ 0, 0 < ⟪H x v,v⟫)
    (hm : (∫⁻ x, ENNReal.ofReal (Real.exp (-V x)) ∂μ.withDensity w) ≠ ∞)
    (π : Measure E) [IsProbabilityMeasure π] (c : ℝ≥0∞)
    (hπ : π = c • (μ.withDensity w).withDensity (fun x => ENNReal.ofReal (Real.exp (-V x)))) :
    (∫⁻ x, ENNReal.ofReal (‖Z x - ∫ y, Z y ∂π‖^2) ∂π) ≤
      ∫⁻ x, ENNReal.ofReal (LinearMap.trace ℝ F ((fderiv ℝ Z x).toLinearMap.comp
        ((shiftedInverse (H x).toLinearMap 0).comp (LinearMap.adjoint (fderiv ℝ Z x).toLinearMap)))) ∂π := by
  exact vector_variance_lemma μ (scalar_brascamp_lieb_proved μ) ho hv hw hz hpos hl hb ht H he hm π c hπ
end P21481
