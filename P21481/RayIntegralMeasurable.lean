import P21481.RayDilation
import P21481.AxisStretch
import P21481.ScaleMeasure
open MeasureTheory Measure Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem ray_integral_measurable {f : E → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun y : E => ∫⁻ r in Ioi (0:ℝ), f (r • y) ∂volume) := by
  apply Measurable.lintegral_prod_right
  exact hf.comp (show Measurable (fun p : E × ℝ => p.2 • p.1) by fun_prop)

omit [FiniteDimensional ℝ E] in
theorem normalize_ray_integral {f : E → ℝ≥0∞} (hf : Measurable f) {y : E} (hy : 0 < ‖y‖) :
    (∫⁻ r in Ioi (0:ℝ), f (r • y) ∂volume) =
      ENNReal.ofReal (‖y‖⁻¹) *
        ∫⁻ r in Ioi (0:ℝ), f (r • (‖y‖⁻¹ • y)) ∂volume := by
  rw [← ray_dilate f hf _ hy,smul_inv_smul₀ hy.ne']
end P21481
