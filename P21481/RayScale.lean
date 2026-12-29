import P21481.RayCoefficients
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e y : E}

theorem rayMono_scale (m n : ℕ) {t : ℝ} (ht : 0 < t) (e y : E) :
    rayMono e m n (t • y) = (t^(2*m)/t^n) * rayMono e m n y := by
  unfold rayMono
  rw [norm_smul,Real.norm_of_nonneg ht.le,real_inner_smul_right,
    mul_pow,mul_pow,pow_mul,mul_inv,mul_pow (t⁻¹),inv_pow t]
  ring

theorem rayF_scale (a : ℕ) {t : ℝ} (ht : 0 < t) (e y : E) :
    rayF e a (t • y) = t^(a+3) • rayF e a y := by
  unfold rayF rayC rayD
  rw [rayMono_scale _ _ ht,rayMono_scale _ _ ht,
    show 2*(a+1) = (a+2)+a by omega,show 2*(a+2) = (a+3)+(a+1) by omega,
    pow_add t (a+2) a,pow_add t (a+3) (a+1),mul_div_cancel_right₀ _ (by positivity),
    mul_div_cancel_right₀ _ (by positivity),smul_smul,smul_add,smul_smul,smul_smul,
    pow_succ t (a+2)]
  module
end P21481
