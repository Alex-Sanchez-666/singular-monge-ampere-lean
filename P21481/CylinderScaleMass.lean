import P21481.CylinderCoordinates
import P21481.CylinderExponents
import P21481.CylinderLimitSplit
import P21481.ProjectedMass
import P21481.ProjectedCylinder
import P21481.ProjectedLIntegral
import P21481.CompactTestBound
import P21481.AxisStretch
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem cylinder_scale_mass (V : Submodule ℝ E) {k : ℕ} (hv : Module.finrank ℝ V = k)
    (u : EntirePotential μ) {d : ℝ} (hu : u.ν = ENNReal.ofReal d • singularRadialMeasure μ)
    {t : ℝ} (ht : 0 < t) {A : Set E} (ha : MeasurableSet A) :
    let b := (t^((1:ℝ)/((k:ℝ)+1)))⁻¹
    let H := fun y => cylinderScale V u.f k t (V.orthogonalProjectionOnto y)
      (Vᗮ.orthogonalProjectionOnto y)
    μ (slopeImage univ H A) = ENNReal.ofReal d *
      (singularRadialMeasure μ).map (V.starProjection + b • Vᗮ.starProjection) A := by
  intro b H
  obtain ⟨hr,he,hpow⟩ := cylinder_exponents k ht
  obtain ⟨T,L,D,hpair,hl,hdt,hd,hT⟩ := cylinder_coordinates V hr ht
  have hH : H = fun y => u.f (T y) / t := by
    funext y
    have h := hT (V.orthogonalProjectionOnto y) (Vᗮ.orthogonalProjectionOnto y)
    have hh : V.starProjection y + Vᗮ.starProjection y = y := by
      rw [V.starProjection_orthogonal_val,add_comm,sub_add_cancel]
    change T (V.starProjection y + Vᗮ.starProjection y) = _ at h
    rw [hh,he] at h
    rw [h]
    rfl
  have hD : ⇑D = ⇑(V.starProjection + b • Vᗮ.starProjection) := funext hd
  have hm := T.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding.measurableSet_image.mpr ha
  have hm' := u.mass (T '' A) hm
  rw [hu,Measure.smul_apply,smul_eq_mul,projected_radial_mass μ T D (div_pos ht hr) hdt ha,
    slope_volume_transform μ T L ht hpair,preimage_univ,← hH,hl,hv,← hpow,hD,mul_left_comm] at hm'
  have hne := (ENNReal.ofReal_pos.mpr (div_pos ht hr)).ne'
  exact (ENNReal.mul_right_inj hne ENNReal.ofReal_ne_top).mp hm'.symm

end P21481
