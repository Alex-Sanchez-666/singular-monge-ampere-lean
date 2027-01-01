import P21481.MedianProfileLaw
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem median_test_volume {d : ℕ} (hd : Module.finrank ℝ E = d) {R s : ℝ}
    (hr : 0 < R) (hs : 0 < s) (g : E → ℝ) (hg : ∀ x, R*s ≤ ‖x‖ → g x = 0) :
    s^d*(∫ y, g y ∂ProbabilityTheory.cond μ (closedBall 0 (R*s))) =
      (R^d*μ.real (ball 0 1))⁻¹ * ∫ y, g y ∂μ := by
  rw [median_cond_ball μ (μ.addHaar_sphere _ _),ProbabilityTheory.cond,
    integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hg x
      (le_of_not_gt (fun h => hx (mem_ball_zero_iff.mpr h)))),
    μ.addHaar_ball_of_pos _ (mul_pos hr hs),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),hd,mul_pow,← measureReal_def]
  have hω : 0 < μ.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_ne_top
  field_simp
end P21481
