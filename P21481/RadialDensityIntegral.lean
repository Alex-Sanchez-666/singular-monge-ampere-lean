import P21481.AxisStretch
import P21481.ScaleMeasure
open MeasureTheory Measure Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem radial_density_integral (μ : Measure E) (g : E → ℝ≥0∞)
    (hg : Measurable g) :
    ∫⁻ x, g x ∂singularRadialMeasure μ =
      ENNReal.ofReal (((Module.finrank ℝ E : ℝ) * μ.real (ball (0:E) 1))⁻¹) *
        ∫⁻ x, ENNReal.ofReal (‖x‖ ^ (1 - (Module.finrank ℝ E : ℝ))) * g x ∂μ := by
  let c := ((Module.finrank ℝ E : ℝ) * μ.real (ball (0:E) 1))⁻¹
  let f := fun x : E => ‖x‖ ^ (1 - (Module.finrank ℝ E : ℝ))
  have hf : Measurable f := measurable_norm.pow_const _
  have hc : 0 ≤ c := by unfold c; positivity
  have hu : Measurable (fun x => ENNReal.ofReal (c * f x)) := (measurable_const.mul hf).ennreal_ofReal
  have hw : Measurable (fun x => ENNReal.ofReal (f x) * g x) := hf.ennreal_ofReal.mul hg
  change (∫⁻ x, g x ∂μ.withDensity (fun x => ENNReal.ofReal (c * f x))) = ENNReal.ofReal c * ∫⁻ x, ENNReal.ofReal (f x) * g x ∂μ
  rw [lintegral_withDensity_eq_lintegral_mul μ hu hg,← lintegral_const_mul _ hw]
  apply lintegral_congr
  intro x
  rw [Pi.mul_apply,ENNReal.ofReal_mul hc,mul_assoc]

omit [BorelSpace E] in
theorem density_constant_pos [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure] :
    0 < ((Module.finrank ℝ E : ℝ) * μ.real (ball (0:E) 1))⁻¹ := by
  have h := Module.finrank_pos (R:=ℝ) (M:=E)
  have hp : 0 < μ.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_ne_top
  positivity
end P21481
