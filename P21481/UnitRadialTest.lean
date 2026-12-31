import P21481.ProjectedNormIntegral
import P21481.UnitProjection
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


theorem unit_radial_test (D : E ≃ₗ[ℝ] E) {f : E → ℝ} (hf : Continuous f) (e : E) :
    ∫⁻ x, ENNReal.ofReal (f (‖x‖ • e)) ∂unitProjection μ D =
      ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (f (r • e)) ∂volume := by
  let g := fun r : ℝ => ENNReal.ofReal (f (r • e))
  have hg : Measurable g := (hf.comp (show Continuous (fun r : ℝ => r • e) by fun_prop)).measurable.ennreal_ofReal
  obtain ⟨hp,hfin⟩ := angular_moment_bounds μ D
  change ∫⁻ x, g ‖x‖ ∂unitProjection μ D = _
  rw [unitProjection,lintegral_smul_measure,smul_eq_mul,projected_norm_integral μ D g hg,
    ← mul_assoc,ENNReal.inv_mul_cancel hp.ne' hfin,one_mul]
end P21481
