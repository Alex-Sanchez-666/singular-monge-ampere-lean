import P21481.Radial
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


omit [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem radial_map_of_haar_map (R : E ≃ₗᵢ[ℝ] E) (h : μ.map R = μ) :
    (singularRadialMeasure μ).map R = singularRadialMeasure μ := by
  let c := ((Module.finrank ℝ E : ℝ) * μ.real (ball (0:E) 1))⁻¹
  let f := fun x : E => ENNReal.ofReal (c * ‖x‖ ^ (1 - (Module.finrank ℝ E : ℝ)))
  have hf : Measurable f :=
    (measurable_const.mul (measurable_norm.pow_const (1 - (Module.finrank ℝ E : ℝ)))).ennreal_ofReal
  ext A hA
  change (μ.withDensity f).map R A = μ.withDensity f A
  rw [Measure.map_apply R.continuous.measurable hA,
    withDensity_apply _ (R.continuous.measurable hA),withDensity_apply _ hA]
  have he := setLIntegral_map (μ:=μ) hA hf R.continuous.measurable
  rw [h] at he
  simpa only [f,Function.comp_apply,R.norm_map] using he.symm
end P21481
