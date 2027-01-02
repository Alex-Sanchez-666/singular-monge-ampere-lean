import P21481.SchauderFrozen
import P21481.HessianKernelDerivative
import P21481.LocalHessian
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem schBall_integral {F : E → E →L[ℝ] E} {x : E} {r M : ℝ}
    (hr : 0 < r) (hz : ∀ w ∉ closedBall x r, F w = 0)
    (hb : ∀ w ∈ closedBall x r, ‖F w‖ ≤ M) :
    ‖∫ w, F w ∂μ‖ ≤ r ^ Module.finrank ℝ E * (M * μ.real (closedBall (0:E) 1)) := by
  let G := fun v => F (x+r • v)
  have he : (∫ w, F w ∂μ) = r ^ Module.finrank ℝ E • ∫ v, G v ∂μ := by
    rw [← integral_add_left_eq_self x (μ:=μ) (f:=F),
      ← Measure.integral_comp_inv_smul_of_nonneg μ G hr.le]
    simp only [G,smul_inv_smul₀ hr.ne']
  have hmem (v : E) : x+r • v ∈ closedBall x r ↔ v ∈ closedBall (0:E) 1 := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos hr,mem_closedBall,dist_zero_right]
    constructor
    · intro h; exact le_of_mul_le_mul_left (by rw [mul_one]; exact h) hr
    · intro h; simpa using mul_le_mul_of_nonneg_left h hr.le
  have hzero : ∀ v ∉ closedBall (0:E) 1, G v = 0 :=
    fun v hv => hz _ (fun h => hv ((hmem v).mp h))
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hr _),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  exact mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const
    measure_closedBall_lt_top (fun v hv => hb _ ((hmem v).mpr hv))) (pow_nonneg hr.le _)

end P21481
