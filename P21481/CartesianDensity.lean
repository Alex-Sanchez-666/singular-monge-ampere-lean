import P21481.VolumeFactor
import P21481.ScaleMeasure
open MeasureTheory Set Metric
open scoped Pointwise ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

noncomputable def cartesianIntegral (L : E ≃ₗ[ℝ] E) (A : Set E) : ℝ≥0∞ :=
  let d := Module.finrank ℝ E
  let C := ((d : ℝ) * μ.real (ball (0:E) 1))⁻¹
  ∫⁻ x in A, ENNReal.ofReal (C * ‖L.symm x‖ ^ (1 - (d : ℝ))) ∂μ

theorem radial_cartesian (L : E ≃ₗ[ℝ] E) {t : ℝ} (ht : 0 < t)
    {A : Set E} (hA : MeasurableSet A) :
    singularRadialMeasure μ (t • (L ⁻¹' A)) =
    ENNReal.ofReal t * (ENNReal.ofReal (volumeFactor L)⁻¹ * cartesianIntegral μ L A) := by
  let d := Module.finrank ℝ E
  let C := ((d : ℝ) * μ.real (ball (0:E) 1))⁻¹
  let f : E → ℝ≥0∞ := fun x => ENNReal.ofReal (C * ‖x‖ ^ (1 - (d : ℝ)))
  have hf : Measurable f :=
    (measurable_const.mul (measurable_norm.pow_const (1 - (d : ℝ)))).ennreal_ofReal
  have hL : Measurable (L:E →ₗ[ℝ] E) := L.toContinuousLinearEquiv.continuous.measurable
  have hi : Measurable L.symm := L.symm.toContinuousLinearEquiv.continuous.measurable
  have he := setLIntegral_map (μ:=μ) hA (hf.comp hi) hL
  rw [μ.map_linearMap_addHaar_eq_smul_addHaar (LinearEquiv.isUnit_det' L).ne_zero,
    Measure.restrict_smul, lintegral_smul_measure, abs_inv] at he
  simp only [Function.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    smul_eq_mul] at he
  have hpre : MeasurableSet (L ⁻¹' A) := hA.preimage hL
  rw [radial_smul μ ht hpre]
  congr 1
  change (μ.withDensity f) (L ⁻¹' A) = _
  rw [withDensity_apply f hpre]
  exact he.symm
end P21481
