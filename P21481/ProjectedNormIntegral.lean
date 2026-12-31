import P21481.RayDilation
import P21481.ProjectedUnitMass
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


theorem projected_norm_integral (D : E ≃ₗ[ℝ] E) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x, g ‖x‖ ∂(singularRadialMeasure μ).map D =
      angularMoment μ D.toLinearMap * ∫⁻ r in Ioi (0:ℝ), g r ∂volume := by
  have hm : Measurable D := D.toContinuousLinearEquiv.continuous.measurable
  rw [lintegral_map (show Measurable (fun x : E => g ‖x‖) from hg.comp measurable_norm) hm]
  have h := singular_polar_integral μ (fun x => g ‖D x‖) (hg.comp hm.norm)
  have he (θ : sphere (0:E) 1) :
      ∫⁻ r in Ioi (0:ℝ), g ‖D (r • (θ:E))‖ ∂volume =
        ENNReal.ofReal (‖D (θ:E)‖⁻¹) * ∫⁻ r in Ioi (0:ℝ), g r ∂volume := by
    have hp : 0 < ‖D (θ:E)‖ := by
      apply norm_pos_iff.mpr
      intro hz
      have hx := D.injective (hz.trans (map_zero D).symm)
      have hn : ‖(θ:E)‖ = 1 := by simp
      simp [hx] at hn
    have hy := ray_dilate g hg (1:ℝ) hp
    simp only [smul_eq_mul,mul_one] at hy
    rw [← hy]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [map_smul,norm_smul,Real.norm_of_nonneg (show 0 < r from hr).le]
  simp_rw [he] at h
  rw [lintegral_mul_const _ (by fun_prop),← mul_assoc] at h
  exact h
end P21481
