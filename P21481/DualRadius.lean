import P21481.SupportHessianSphere
import P21481.BallSupport
open TopologicalSpace Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def dualRadius (d : ℕ) (s : ℝ) := (s / (d+1:ℝ)) ^ (d:ℝ)⁻¹

theorem dualRadius_deriv (d : ℕ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (dualRadius d) (dualRadius d s / ((d:ℝ)*s)) s := by
  have hq : 0 < s / (d+1:ℝ) := by positivity
  have hd := ((hasDerivAt_id' s).div_const (d+1:ℝ)).rpow_const (p := (d:ℝ)⁻¹)
    (Or.inl hq.ne')
  apply hd.congr_deriv
  unfold dualRadius
  rw [Real.rpow_sub hq, Real.rpow_one]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  have he : (d+1:ℝ) ≠ 0 := by positivity
  field_simp

end P21481
