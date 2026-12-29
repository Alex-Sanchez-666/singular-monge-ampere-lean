import P21481.BallRadial
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Pow
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Set E} {H : E → ℝ} {F : E → E}


open Filter Topology
theorem ballInverse_diff (n : ℕ) (y : E) : DifferentiableAt ℝ (ballInverse n) y := by
  by_cases hy : y = 0
  · subst y
    suffices HasFDerivAt (ballInverse n) (0 : E →L[ℝ] ℝ) 0 from this.differentiableAt
    rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
    intro ε hε
    have ht : ContinuousAt (fun z : E => ‖z‖^(n+1)/((n:ℝ)+2)) 0 := by fun_prop
    filter_upwards [ht.eventually (gt_mem_nhds (show ‖(0:E)‖^(n+1)/((n:ℝ)+2) < ε by
      simpa using hε))] with z hz
    simp [ballInverse,Real.norm_of_nonneg (by positivity : 0 ≤ ‖z‖^(n+2)/((n:ℝ)+2))]
    rw [pow_succ ‖z‖ (n+1),mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (le_of_lt hz) (norm_nonneg _)
  unfold ballInverse
  simp only [div_eq_mul_inv]
  exact ((differentiableAt_id.norm ℝ hy).pow (n+2)).mul_const _
end P21481
