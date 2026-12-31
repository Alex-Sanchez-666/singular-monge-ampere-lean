import P21481.EllipticAnnularReplacement
import Mathlib.Analysis.Calculus.ContDiff.RCLike
open Set Metric
open scoped RealInnerProductSpace ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem model_smooth_off_zero {x : E} (hx : x ≠ 0) (d : ℕ) (vol : ℝ) :
    ContDiffAt ℝ ∞ (modelRadial d vol) x := by
  unfold modelRadial
  exact (contDiffAt_const.mul ((contDiffAt_id.norm ℝ hx).rpow_const_of_ne
    (norm_ne_zero_iff.mpr hx))).div_const _

theorem model_hessian_smooth {x : E} (hx : x ≠ 0) (d : ℕ) (vol : ℝ) :
    ContDiffAt ℝ 1 (fderiv ℝ (gradient (modelRadial d vol))) x := by
  let L := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h : ContDiffAt ℝ ∞ (gradient (modelRadial d vol)) x :=
    L.contDiff.contDiffAt.comp x ((model_smooth_off_zero hx d vol).fderiv_right (by simp))
  exact h.fderiv_right (by simp)

end P21481
