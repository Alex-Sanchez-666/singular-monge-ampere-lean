import P21481.RadialDensityIntegral
import P21481.AxisNorm
import P21481.AxisStretch
import P21481.ScaleMeasure
open MeasureTheory Measure Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem radial_map_isometry (μ : Measure E) (U : E ≃ₗᵢ[ℝ] F) :
    (singularRadialMeasure μ).map U = singularRadialMeasure (μ.map U) := by
  have hm : Measurable U := U.continuous.measurable
  have hb : U ⁻¹' ball (0:F) 1 = ball (0:E) 1 := by ext; simp
  have hv : (μ.map U).real (ball (0:F) 1) = μ.real (ball (0:E) 1) := by
    rw [measureReal_def,Measure.map_apply hm measurableSet_ball,hb,measureReal_def]
  ext A hA
  let g := A.indicator (1 : F → ℝ≥0∞)
  have hg : Measurable g := measurable_one.indicator hA
  have hi (ξ : Measure F) : ξ A = ∫⁻ x, g x ∂ξ := (lintegral_indicator_one hA).symm
  have ht : Measurable (fun x : F => ENNReal.ofReal (‖x‖ ^ (1-(Module.finrank ℝ F : ℝ))) * g x) :=
    (measurable_norm.pow_const _).ennreal_ofReal.mul hg
  rw [hi,hi (singularRadialMeasure (μ.map U)),lintegral_map hg hm,
    radial_density_integral μ _ (show Measurable (fun x => g (U x)) from hg.comp hm),
    radial_density_integral (μ.map U) _ hg,lintegral_map ht hm,hv,U.toLinearEquiv.finrank_eq]
  simp only [U.norm_map]
end P21481
