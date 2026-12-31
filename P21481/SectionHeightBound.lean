import P21481.VolumeFactor
open MeasureTheory Set Metric
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem section_inverse_volume_bound (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : 0 < Module.finrank ℝ E) (T : E ≃ₗ[ℝ] E) {s : ℝ} (hs : 0 < s)
    (h : ∀ w, ‖T w‖ ≤ s * ‖w‖) :
    (volumeFactor T ^ 2) ^ ((Module.finrank ℝ E : ℝ)⁻¹) ≤ s^2 := by
  have hi : T '' ball (0:E) 1 ⊆ ball (0:E) s := by
    rintro _ ⟨w,hw,rfl⟩
    exact mem_ball_zero_iff.mpr ((h w).trans_lt
      (mul_lt_of_lt_one_right hs (mem_ball_zero_iff.mp hw)))
  have hm := ENNReal.toReal_mono measure_ball_ne_top (measure_mono (μ := μ) hi)
  have hv := volumeFactor_pos T
  rw [scaled_slope_measure,μ.addHaar_ball_of_pos 0 hs,ENNReal.toReal_mul,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hv.le,ENNReal.toReal_ofReal (by positivity)] at hm
  have h' := le_of_mul_le_mul_right hm
    (ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_ne_top)
  refine (Real.rpow_le_rpow (sq_nonneg _) (pow_le_pow_left₀ hv.le h' 2)
    (by positivity : 0 ≤ (Module.finrank ℝ E : ℝ)⁻¹)).trans_eq ?_
  rw [← pow_mul,mul_comm, pow_mul,Real.pow_rpow_inv_natCast (sq_nonneg _) hd.ne']

end P21481
