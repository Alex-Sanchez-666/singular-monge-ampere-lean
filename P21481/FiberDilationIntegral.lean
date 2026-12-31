import P21481.AxisStretch
import P21481.ScaleMeasure
open MeasureTheory Measure Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem fiber_dilation_integral (κ : Measure E) [κ.IsAddHaarMeasure]
    (g : E → ℝ≥0∞) (hg : Measurable g) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, g x ∂κ = ENNReal.ofReal (r ^ Module.finrank ℝ E) *
      ∫⁻ y, g (r • y) ∂κ := by
  have h := lintegral_map (μ:=κ) (hg.comp (measurable_const_smul r))
    (measurable_const_smul r⁻¹)
  rw [κ.map_addHaar_smul (inv_ne_zero hr.ne'),lintegral_smul_measure] at h
  simpa only [Function.comp_apply,smul_inv_smul₀ hr.ne',smul_eq_mul,inv_pow,inv_inv,
    abs_of_pos (pow_pos hr _)] using h.symm
end P21481
