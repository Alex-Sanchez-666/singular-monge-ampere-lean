import P21481.EllipsoidMass
import P21481.VolumeFactor
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


theorem moment_as_projected_mass (D : E ≃ₗ[ℝ] E) :
    angularMoment μ (D:E →ₗ[ℝ] E) = (singularRadialMeasure μ).map D (ball 0 1) := by
  rw [Measure.map_apply (show Measurable D from D.toContinuousLinearEquiv.continuous.measurable)
    measurableSet_ball]
  have he : D ⁻¹' ball (0:E) 1 = {x | ‖D x‖ < 1} := by
    ext x
    exact mem_ball_zero_iff
  rw [he,radial_ellipsoid μ D one_pos,ENNReal.ofReal_one,one_mul]
end P21481
