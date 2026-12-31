import P21481.AffineSlopeTest
import P21481.HessianTangentError
import P21481.ReplacementLemma
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem last_scale_slope {x p g : E} {U W : E → ℝ} {k s M C ε B : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1) (he : s^2 ≤ ε) (hm : 0 < M)
    (hc : 0 < C) (hb : 0 < B) (hp : p ∈ slopes univ U x)
    (hg : ‖g‖ ≤ 4*C*M*ε*(1-s))
    (hf : ∀ y ∈ ball x (s^2), |removePlane U g k y - W y| ≤ M*ε*s^3)
    (hd : ∀ y ∈ ball x (s^2), ContDiffAt ℝ 2 W y ∧ ‖fderiv ℝ (gradient W) y‖ ≤ B) :
    ‖p - gradient W x‖ ≤ (4*C*M + 4*M + 2*B)*ε := by
  have he' := lt_of_lt_of_le (by positivity : 0 < s^2) he
  have h := affine_slope_test (by positivity : 0 < s^2) hp (gradient W x) hf
    (hessian_tangent_error (by positivity) hb.le (fun y hy => (hd y hy).1) (fun y hy => (hd y hy).2))
  rw [show 4*(M*ε*s^3)/s^2 = 4*M*ε*s by field_simp] at h
  linarith [mul_le_mul_of_nonneg_left he hb.le,
    mul_le_mul_of_nonneg_left hs' (show 0 ≤ M*ε by positivity),
    show 0 ≤ C*M*ε*s by positivity]

end P21481
