import P21481.IsometryHaar
import P21481.RadialRotation
import P21481.ProjectedUnitMass
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


omit [Nontrivial E] in
theorem radial_rotate_input (D : E ≃ₗ[ℝ] E) (S : E ≃ₗᵢ[ℝ] E) :
    (singularRadialMeasure μ).map (S.toLinearEquiv.trans D) =
      (singularRadialMeasure μ).map D := by
  have h := radial_map_of_haar_map μ S (isometry_haar_map μ S)
  have hd : Measurable D := D.toContinuousLinearEquiv.continuous.measurable
  change (singularRadialMeasure μ).map (D ∘ S) = _
  rw [← Measure.map_map hd S.continuous.measurable,h]

theorem moment_rotate_input (D : E ≃ₗ[ℝ] E) (S : E ≃ₗᵢ[ℝ] E) :
    angularMoment μ (S.toLinearEquiv.trans D).toLinearMap =
      angularMoment μ D.toLinearMap := by
  rw [moment_as_projected_mass μ (S.toLinearEquiv.trans D),
    moment_as_projected_mass μ D,radial_rotate_input]
end P21481
