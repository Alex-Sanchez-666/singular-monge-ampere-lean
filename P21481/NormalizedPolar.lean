import P21481.EllipsoidComparison
import P21481.RayDilation
open MeasureTheory Metric Set
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Angular pushforward written as a weighted integral against the
original sphere measure, with the normalizing moment cancelled. -/
theorem normalized_polar_integral (T B : E ≃ₗ[ℝ] E) {s : ℝ} (hs : 0 < s)
    (hBT : ∀ x : E, B (T x) = s • x)
    (f : E → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f (T.symm x) ∂singularRadialMeasure μ =
      sphereFactor μ * ∫⁻ θ, (ENNReal.ofReal s * ENNReal.ofReal (‖B (θ:E)‖⁻¹)) *
        ∫⁻ r in Ioi (0:ℝ), f (r • (‖B (θ:E)‖⁻¹ • B (θ:E))) ∂volume ∂μ.toSphere := by
  change ∫⁻ x, (f ∘ T.symm) x ∂singularRadialMeasure μ = _
  rw [singular_polar_integral μ (f ∘ T.symm)
    (hf.comp T.symm.toContinuousLinearEquiv.continuous.measurable)]
  congr 1
  apply lintegral_congr
  intro θ
  have hn : 0 < ‖B (θ:E)‖ := by
    apply norm_pos_iff.mpr
    rw [ne_eq,map_eq_zero_iff B B.injective]
    intro h
    have he : ‖(θ:E)‖ = 1 := by simp
    simp [h] at he
  have he : T.symm (θ:E) = (‖B (θ:E)‖ / s) • (‖B (θ:E)‖⁻¹ • B (θ:E)) := by
    have hh := hBT (T.symm (θ:E))
    rw [T.apply_symm_apply] at hh
    rw [smul_smul,show ‖B (θ:E)‖ / s * ‖B (θ:E)‖⁻¹ = s⁻¹ by field_simp,
      hh, inv_smul_smul₀ hs.ne']
  simp only [Function.comp_apply,map_smul,he]
  rw [ray_dilate f hf _ (div_pos hn hs), inv_div,div_eq_mul_inv,ENNReal.ofReal_mul hs.le]
end P21481
