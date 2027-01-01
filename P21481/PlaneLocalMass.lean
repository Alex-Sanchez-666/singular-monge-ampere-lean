import P21481.EntirePotential
import P21481.Radial
import P21481.Restriction
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem plane_local_mass (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : Module.finrank ℝ E = 2) (u : EntirePotential μ) {D : ℝ} (hD : 0 < D)
    (hu : u.ν = ENNReal.ofReal D • singularRadialMeasure μ)
    {S : Set E} (ho : IsOpen S) (A : Set E) (ha : A ⊆ S) (hA : MeasurableSet A) :
    μ (slopeImage S u.f A) =
      ∫⁻ z in A, ENNReal.ofReal (D/(2*μ.real (ball (0:E) 1))/‖z‖) ∂μ := by
  rw [slopeImage_restrict u.convex (subset_univ S) (ho.interior_eq.symm ▸ ha : A ⊆ interior S),
    ← u.mass A hA, hu, Measure.smul_apply, smul_eq_mul, singularRadialMeasure,
    withDensity_apply _ hA, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro z
  rw [← ENNReal.ofReal_mul hD.le,hd]
  norm_num [div_eq_mul_inv, mul_assoc]
  rw [Real.rpow_neg_one]
end
end P21481
