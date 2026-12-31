import P21481.TwoPoleLaw
import P21481.RayIntegralMeasurable
import P21481.AxisStretch
import P21481.ScaleMeasure
open MeasureTheory Measure Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem two_pole_polar (e : E) (m : ℝ≥0∞) {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂(m • twoPoleLaw e)) =
      ∫⁻ θ, ∫⁻ r in Ioi (0:ℝ), f (r • θ) ∂volume
        ∂((m * (2:ℝ≥0∞)⁻¹) • (Measure.dirac e + Measure.dirac (-e))) := by
  have hp : Measurable (fun r : ℝ => r • e) := by fun_prop
  have hm : Measurable (fun r : ℝ => -(r • e)) := by fun_prop
  rw [twoPoleLaw,smul_smul,lintegral_smul_measure,lintegral_smul_measure,
    lintegral_add_measure,lintegral_add_measure,lintegral_map hf hp,lintegral_map hf hm,
    lintegral_dirac,lintegral_dirac]
  simp only [smul_neg]
end P21481
