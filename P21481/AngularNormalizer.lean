import P21481.AngularMomentBounds
import P21481.RadialDensityIntegral
import P21481.AxisStretch
import P21481.ScaleMeasure
open MeasureTheory Measure Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem angular_normalizer [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (T : E ≃ₗ[ℝ] E) {c : ℝ≥0∞} (hc : 0 < c) (ht : c ≠ ∞) :
    0 < c * sphereFactor μ ∧
    (c * sphereFactor μ) * (∫⁻ θ, ENNReal.ofReal (‖T (θ:E)‖⁻¹) ∂μ.toSphere) ≠ ∞ := by
  have hp : 0 < sphereFactor μ := ENNReal.ofReal_pos.mpr (density_constant_pos μ)
  refine ⟨ENNReal.mul_pos hc.ne' hp.ne',?_⟩
  rw [mul_assoc]
  exact ENNReal.mul_ne_top ht (angular_moment_bounds μ T).2
end P21481
