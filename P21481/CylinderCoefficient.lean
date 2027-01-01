import P21481.BaseSupportSlopes
import P21481.SplitSlopeImage
import P21481.OrthogonalRectangleVolume
import P21481.PowerSlopeMass
import P21481.ProjectedPuncturedMass
import P21481.ProjectedBallMoment
import P21481.CylinderCoefficientAlgebra
import P21481.CylinderExactSplit
import P21481.ModelRadialMass
import P21481.NormalizeDensity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem cylinder_coefficient (V : Submodule ℝ E) {k : ℕ}
    (hv : Module.finrank ℝ V = k) (hk : 0 < k)
    {J : Set Vᗮ} (hj : IsCompact J) (hconv : Convex ℝ J) (hi : (interior J).Nonempty)
    {H : E → ℝ} {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (he : ∀ (x : V) (z : Vᗮ), H ((x:E)+(z:E)) =
      c * ‖x‖ ^ (1+1/(k:ℝ)) + baseSupport J z)
    (hm : ∀ A, MeasurableSet A →
      (ENNReal.ofReal d • (singularRadialMeasure volume).map V.starProjection) A =
        volume (slopeImage univ H A)) :
    c = (d*(angularMoment volume V.starProjection.toLinearMap).toReal /
      (volume.real (ball (0:V) 1) * volume.real J))^((k:ℝ)⁻¹) / (1+1/(k:ℝ)) := by
  let : Nontrivial V := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ V)
  have hw : 0 < volume.real (ball (0:V) 1) := inv_pos.mp (ball_density_pos volume)
  have hj' : 0 < volume.real J := ENNReal.toReal_pos
    ((isOpen_interior.measure_pos volume hi).trans_le (measure_mono interior_subset)).ne'
    hj.measure_lt_top.ne
  apply cylinder_coefficient_algebra hk hc hd hw hj'
  obtain ⟨ha,heq⟩ := projected_punctured_mass volume V
  have h := hm _ ha
  let G := fun x : V => c * ‖x‖ ^ (1+1/(k:ℝ))
  rw [Measure.smul_apply,smul_eq_mul,heq,projected_ball_moment volume V,
    split_slope_image V G (baseSupport J) H he,
    baseSupport_zero_slopes hj hconv (hi.mono interior_subset),orthogonal_rectangle_volume] at h
  have hG := power_slope_mass (volume : Measure V) hk hv hc
  change volume (slopeImage univ G (ball 0 1 \ {0})) = _ at hG
  rw [hG] at h
  rwa [show volume.real J = (volume J).toReal by rfl,ENNReal.ofReal_toReal hj.measure_lt_top.ne]

end P21481
