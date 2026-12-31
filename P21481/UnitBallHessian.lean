import P21481.TiltedHessian
import P21481.EllipticAnnularReplacement
import P21481.DeterminantLinearization
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem unit_ball_hessian (V : E → ℝ) (x z : E) {r : ℝ} (hr : 0 < r)
    (hv : ContDiffAt ℝ 2 V (x + r • z)) :
    fderiv ℝ (gradient (fun w => V (x + r • w) / r^2)) z =
      fderiv ℝ (gradient V) (x + r • z) := by
  let L := r • ContinuousLinearMap.id ℝ E
  let p := -(r⁻¹ • x)
  have he (w : E) : L (w-p) = x + r • w := by
    simp [L,p,smul_add,smul_inv_smul₀ hr.ne',add_comm]
  have h := tilted_hessian V L p 0 (r^2)⁻¹ 0 (y := z) (by rw [he]; exact hv)
  simp only [he,inner_zero_left,add_zero] at h
  simp only [div_eq_inv_mul]
  rw [h]
  ext1 v
  apply ext_inner_right ℝ
  intro w
  rw [smul_apply,real_inner_smul_left,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.comp_apply]
  simp only [L,smul_apply,ContinuousLinearMap.id_apply,map_smul,
    real_inner_smul_left,real_inner_smul_right]
  field_simp

end P21481
