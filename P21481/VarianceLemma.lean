import P21481.NonsmoothBrascampLieb
import P21481.WeightedVarianceOfSmoothGlobal
import P21481.GradientHessian
open Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The inverse is defined by positive definiteness on the full measure set,
and its values off that set do not affect the statement. -/
theorem variance_lemma (bl : ScalarBrascampLieb μ)
    {D : Set E} {w : E → ℝ≥0∞} {V : E → ℝ} {Z : E → E}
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
      ∫⁻ x, ENNReal.ofReal (LinearMap.trace ℝ E ((fderiv ℝ Z x).toLinearMap.comp
        ((shiftedInverse (H x).toLinearMap 0).comp (LinearMap.adjoint (fderiv ℝ Z x).toLinearMap)))) ∂π := by
  refine nonsmooth_brascamp_lieb μ bl ho hv hw hz hpos hl hb ht
    (fun x => shiftedInverse (H x).toLinearMap 0) ?_ hm π c hπ
  filter_upwards [he] with x hx
  refine ⟨H x,hx.1,hx.2,?_⟩
  have hi : ∃ L : E →ₗ[ℝ] E, ∀ v, L ((H x).toLinearMap v + (0:ℝ) • v) = v := by
    simpa only [zero_smul,add_zero] using positive_form_inverse (H x).toLinearMap hx.2
  unfold shiftedInverse
  rw [dite_eq_left hi]
  intro v
  have hh := hi.choose_spec v
  rw [zero_smul,add_zero] at hh
  exact hh

end P21481
