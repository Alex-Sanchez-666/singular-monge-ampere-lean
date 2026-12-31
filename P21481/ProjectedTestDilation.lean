import P21481.ProjectedDilation
import P21481.RayDilation
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


omit [Nontrivial E] in
theorem projected_test_dilation (D : E ≃ₗ[ℝ] E) {R : ℝ} (hR : 0 < R)
    (g : E → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x, g (R • x) ∂(singularRadialMeasure μ).map D =
      ENNReal.ofReal R⁻¹ * ∫⁻ x, g x ∂(singularRadialMeasure μ).map D := by
  rw [← lintegral_map hg (measurable_const_smul R),projected_dilation μ D hR,
    lintegral_smul_measure,smul_eq_mul]
end P21481
