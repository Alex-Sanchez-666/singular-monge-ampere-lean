import P21481.SchauderHessianTransfer
import P21481.SchauderBallIntegral
import P21481.SchauderPull
import P21481.HessianKernelDerivative
import P21481.LocalHessian
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem schWeighted_bound {f g : E → ℝ} {x : E} {r M J : ℝ}
    (hr : 0 < r) (hJ : 0 ≤ J) (hf : ContDiff ℝ 2 f)
    (hz : ∀ v, 1 ≤ ‖v‖ → f v = 0)
    (hm : ∀ v, ‖v‖ ≤ 1 → ‖fderiv ℝ (gradient f) v‖ ≤ M)
    (hg : ∀ w ∈ closedBall x r, |g w| ≤ J) :
    let k := fun w => f (r⁻¹ • (w-x))
    ‖∫ w, g w • fderiv ℝ (gradient k) w ∂μ‖ ≤
      r ^ Module.finrank ℝ E * (J * ((r⁻¹)^2 * M) * μ.real (closedBall (0:E) 1)) := by
  intro k
  have hk : ContDiff ℝ 2 k := hf.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))
  apply schBall_integral μ (x:=x) hr
  · intro w hw
    rw [schHessian_zero hk (fun h => hw (schPull_support hz x hr h)),smul_zero]
  · intro w hw
    have hv : ‖r⁻¹ • (w-x)‖ ≤ 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,← div_eq_inv_mul,div_le_one hr,
        ← dist_eq_norm]
      exact mem_closedBall.mp hw
    unfold k
    rw [norm_smul,Real.norm_eq_abs,schPull_hessian hf,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (r⁻¹))]
    exact mul_le_mul (hg w hw) (mul_le_mul_of_nonneg_left (hm _ hv) (sq_nonneg _))
      (by positivity) hJ

theorem schAverage_bound {f u : E → ℝ} {x : E} {r M J : ℝ}
    (hr : 0 < r) (hJ : 0 ≤ J) (hf : ContDiff ℝ 2 f)
    (hz : ∀ v, 1 ≤ ‖v‖ → f v = 0)
    (hm : ∀ v, ‖v‖ ≤ 1 → ‖fderiv ℝ (gradient f) v‖ ≤ M)
    (hp : 0 < ∫ v, f v ∂μ)
    (hu : ∀ w ∈ closedBall x r, ContDiffAt ℝ 2 u w ∧ |u w| ≤ J) :
    r^2 * ‖∫ w, schDilation μ f x r w • fderiv ℝ (gradient u) w ∂μ‖ ≤
      M * μ.real (closedBall (0:E) 1) / (∫ v, f v ∂μ) * J := by
  let k := fun w => f (r⁻¹ • (w-x))
  let A := r ^ Module.finrank ℝ E * ∫ v, f v ∂μ
  have ha : 0 < A := mul_pos (pow_pos hr _) hp
  have hk : ContDiff ℝ 2 k := hf.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))
  have he (w : E) : schDilation μ f x r w = A⁻¹ * k w := (div_eq_inv_mul _ _)
  simp_rw [he,mul_smul]
  rw [integral_smul,schHessian_transfer μ hk (schPull_support hz x hr) (fun w hw => (hu w hw).1),
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (schWeighted_bound μ hr hJ hf hz hm (fun w hw => (hu w hw).2))
      (inv_pos.mpr ha).le) (sq_nonneg r)).trans_eq ?_
  unfold A
  field_simp

end P21481
