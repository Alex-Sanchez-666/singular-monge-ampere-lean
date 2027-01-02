import P21481.BLExponential
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {R : ℝ} {F g A : E → ℝ}

theorem bl_ball_integrable (R : ℝ) (hf : Continuous F) : IntegrableOn F (ball (0:E) R) μ :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

theorem bl_lower_integral (hF : Continuous F) (hg : Continuous g)
    (hz : (∫ x in ball (0:E) R, Real.exp (-F x) * g x ∂μ) = 0)
    {a t : ℝ} (hl : ∀ x ∈ ball (0:E) R,
      1 + t*g x + a*t^2*(g x)^2 ≤ Real.exp (t*g x)) :
    (∫ x in ball (0:E) R, Real.exp (-F x) ∂μ) +
      a*t^2 * (∫ x in ball (0:E) R, Real.exp (-F x) * (g x)^2 ∂μ) ≤
      ∫ x in ball (0:E) R, Real.exp (-F x + t*g x) ∂μ := by
  let W := fun x => Real.exp (-F x)
  have hw : Continuous W := (show Continuous (fun x => Real.exp (-F x)) by fun_prop)
  have h1 := bl_ball_integrable μ R hw
  have h2 := bl_ball_integrable μ R (show Continuous (fun x => t * (W x * g x)) by fun_prop)
  have h3 := bl_ball_integrable μ R (show Continuous (fun x => a*t^2 * (W x * (g x)^2)) by fun_prop)
  have h := integral_mono_ae ((h1.add h2).add h3)
    (bl_ball_integrable μ R (show Continuous (fun x => Real.exp (-F x + t*g x)) by fun_prop)) (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      simp only [Pi.add_apply,W,Real.exp_add]
      linarith [mul_le_mul_of_nonneg_left (hl x hx) (Real.exp_pos (-F x)).le])
  rw [integral_add' (h1.add h2) h3,integral_add' h1 h2,integral_const_mul,integral_const_mul] at h
  simp only [
    W,hz,mul_zero,add_zero] at h
  exact h

theorem bl_upper_integral (hF : Continuous F) (hA : Continuous A)
    {b M : ℝ} (hb : 0 ≤ b) (hm : ∀ x ∈ ball (0:E) R, 0 ≤ A x ∧ A x ≤ M) :
    (∫ x in ball (0:E) R, Real.exp (-F x + b*A x) ∂μ) ≤
      (∫ x in ball (0:E) R, Real.exp (-F x) ∂μ) +
      b*Real.exp (b*M) * (∫ x in ball (0:E) R, Real.exp (-F x) * A x ∂μ) := by
  have h1 := bl_ball_integrable μ R (show Continuous (fun x => Real.exp (-F x)) by fun_prop)
  have h2 := bl_ball_integrable μ R
    (show Continuous (fun x => b*Real.exp (b*M) * (Real.exp (-F x) * A x)) by fun_prop)
  rw [← integral_const_mul,← integral_add' h1 h2]
  apply integral_mono_ae (bl_ball_integrable μ R (by fun_prop)) (h1.add h2)
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  simp only [Pi.add_apply,Real.exp_add]
  have ht := bl_exp_upper (mul_nonneg hb (hm x hx).1) (mul_le_mul_of_nonneg_left (hm x hx).2 hb)
  linarith [mul_le_mul_of_nonneg_left ht (Real.exp_pos (-F x)).le]
end P21481
