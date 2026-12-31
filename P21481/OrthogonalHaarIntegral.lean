import Mathlib.MeasureTheory.Measure.Haar.Unique
import P21481.AxisStretch
import P21481.ScaleMeasure
open MeasureTheory Measure Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem orthogonal_haar_integral (μ : Measure E) [μ.IsAddHaarMeasure]
    (V : Submodule ℝ E) (ν : Measure V) [ν.IsAddHaarMeasure]
    (κ : Measure Vᗮ) [κ.IsAddHaarMeasure] :
    ∃ c : ℝ≥0∞, ∀ g : E → ℝ≥0∞, Measurable g →
      ∫⁻ x, g x ∂μ = c * ∫⁻ v, ∫⁻ w, g ((v:E)+(w:E)) ∂κ ∂ν := by
  let F := V.prodEquivOfIsCompl _ V.isCompl_orthogonal
  have hc : Continuous F := F.toLinearMap.continuous_of_finiteDimensional
  have : IsAddHaarMeasure ((ν.prod κ).map F) :=
    F.toContinuousLinearEquiv.isAddHaarMeasure_map _
  let c : ℝ≥0∞ := addHaarScalarFactor μ ((ν.prod κ).map F)
  have he : μ = c • (ν.prod κ).map F := isAddLeftInvariant_eq_smul _ _
  refine ⟨c,?_⟩
  intro g hg
  have hh : Measurable (fun x : V × Vᗮ => g (F x)) := hg.comp hc.measurable
  rw [he,lintegral_smul_measure,smul_eq_mul,lintegral_map hg hc.measurable,
    lintegral_prod _ hh.aemeasurable]
  rfl
end P21481
