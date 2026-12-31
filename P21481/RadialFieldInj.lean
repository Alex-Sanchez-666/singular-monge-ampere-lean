import P21481.BallJacobian
import P21481.ModelRadialSections
import P21481.GradientSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem radial_field_inj {K p : ℝ} (hK : 0 < K) (hp : 0 < p) :
    InjOn (fun y : E => (K * ‖y‖ ^ (p-1)) • y) {0}ᶜ := by
  have hn (x : E) (hx : x ≠ 0) : ‖(K * ‖x‖ ^ (p-1)) • x‖ = K * ‖x‖ ^ p := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_assoc,
      Real.rpow_sub (norm_pos_iff.mpr hx) p 1,Real.rpow_one,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]
  intro x hx y hy he
  change x ≠ 0 at hx
  change y ≠ 0 at hy
  have h := congrArg norm he
  change (K * ‖x‖ ^ (p-1)) • x = (K * ‖y‖ ^ (p-1)) • y at he
  change ‖(K * ‖x‖ ^ (p-1)) • x‖ = ‖(K * ‖y‖ ^ (p-1)) • y‖ at h
  rw [hn x hx,hn y hy,mul_right_inj' hK.ne'] at h
  have heq := Real.rpow_left_injOn hp.ne' (show 0 ≤ ‖x‖ from norm_nonneg _) (show 0 ≤ ‖y‖ from norm_nonneg _) h
  rw [heq] at he
  exact smul_right_injective E (by positivity : K * ‖y‖ ^ (p-1) ≠ 0) he

end P21481
