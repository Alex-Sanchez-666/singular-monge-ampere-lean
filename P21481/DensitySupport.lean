import P21481.WeightedVarianceOfSmoothGlobal
import P21481.GradientHessian
open Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [BorelSpace E] [NormedAddCommGroup E] in
theorem density_support (μ : Measure E) {D : Set E} (hd : MeasurableSet D)
    {w : E → ℝ≥0∞} (hw : ∀ x ∉ D, w x = 0) :
    ∀ᵐ x ∂μ.withDensity w, x ∈ D := by
  have he : D.indicator w = w := by
    funext x
    by_cases hx : x ∈ D
    · exact indicator_of_mem hx _
    rw [indicator_of_notMem hx,hw x hx]
  rw [← he,withDensity_indicator hd]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hd)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [BorelSpace E] [NormedAddCommGroup E] in
theorem normalized_support {ν : Measure E} {D : Set E} (hs : ∀ᵐ x ∂ν, x ∈ D)
    (ρ : E → ℝ≥0∞) (c : ℝ≥0∞) : ∀ᵐ x ∂c • ν.withDensity ρ, x ∈ D := by
  have h : ∀ᵐ x ∂ν.withDensity ρ, x ∈ D := (withDensity_absolutelyContinuous ν ρ).ae_le hs
  rw [ae_iff] at h ⊢
  rw [Measure.smul_apply,h,smul_zero]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem continuous_on_ae {ν : Measure E} {D : Set E} (ho : IsOpen D)
    (hs : ∀ᵐ x ∂ν, x ∈ D) {Y : Type*} [NormedAddCommGroup Y] [MeasurableSpace Y]
    [BorelSpace Y] {f : E → Y} (hf : ContinuousOn f D) : AEMeasurable f ν := by
  classical
  apply (hf.measurable_piecewise (continuousOn_const (c := (0:Y))) ho.measurableSet).aemeasurable.congr
  filter_upwards [hs] with x hx
  simp [hx]

end P21481
