import P21481.HaarPolar
open Set Metric MeasureTheory
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

noncomputable def sphereFactor (μ : Measure E) : ℝ≥0∞ :=
  ENNReal.ofReal (((Module.finrank ℝ E : ℝ) * μ.real (ball (0:E) 1))⁻¹)

/-- Polar coordinates for the singular source. The power in the polar
Jacobian cancels the density, leaving ordinary length along each ray. -/
theorem singular_polar_integral (f : E → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂singularRadialMeasure μ =
      sphereFactor μ * ∫⁻ θ, ∫⁻ r in Ioi (0:ℝ), f (r • (θ:E)) ∂volume ∂μ.toSphere := by
  let d := Module.finrank ℝ E
  let C := ((d:ℝ) * μ.real (ball (0:E) 1))⁻¹
  let g := fun x : E => ENNReal.ofReal (C * ‖x‖ ^ (1 - (d:ℝ)))
  have hg : Measurable g :=
    (measurable_const.mul (measurable_norm.pow_const (1 - (d:ℝ)))).ennreal_ofReal
  change ∫⁻ x, f x ∂(μ.withDensity g) = _
  rw [lintegral_withDensity_eq_lintegral_mul μ hg hf,haar_polar_integral μ _ (hg.mul hf)]
  rw [← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_congr
  intro θ
  rw [Measure.volumeIoiPow,lintegral_withDensity_eq_lintegral_mul _
    ((measurable_subtype_coe.pow_const _).ennreal_ofReal) (by fun_prop)]
  rw [← lintegral_subtype_comap measurableSet_Ioi (fun r : ℝ => f (r • (θ:E))),
    ← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_congr
  intro r
  have hr : 0 < (r:ℝ) := r.property
  have hn : ‖(θ:E)‖ = 1 := by simp
  have hd : 0 < d := Module.finrank_pos
  have hh : (r:ℝ) ^ (d-1) * (r:ℝ) ^ (1 - (d:ℝ)) = 1 := by
    rw [← Real.rpow_natCast,← Real.rpow_add hr]
    rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
    ring_nf
    exact Real.rpow_zero _
  simp only [Pi.mul_apply,g,norm_smul,Real.norm_of_nonneg hr.le,hn,mul_one]
  rw [← mul_assoc,← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
  change ENNReal.ofReal ((r:ℝ)^(d-1) * (C * (r:ℝ)^(1-(d:ℝ)))) * _ = _
  rw [mul_left_comm ((r:ℝ)^(d-1)) C,hh,mul_one]
  rfl
end P21481
