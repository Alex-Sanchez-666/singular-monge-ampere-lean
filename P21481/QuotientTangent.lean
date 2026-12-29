import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
namespace P21481

/-- Tangent inequality for the scalar quotient, from log concavity. -/
theorem quotient_tangent {m n : ℕ} (hm : n < m) {R t : ℝ} (hr : 0 < R) (ht : 0 < t) :
    1 + (m:ℝ)*(R-1) - (n:ℝ)*(t-1) ≤ R^m / t^n := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (R^m / t^n)/R by positivity)
  have g := Real.log_le_sub_one_of_pos (div_pos ht hr)
  have f := Real.log_le_sub_one_of_pos (div_pos one_pos hr)
  rw [Real.log_div (by positivity) hr.ne',Real.log_div (by positivity) (by positivity),
    Real.log_pow,Real.log_pow] at h
  rw [Real.log_div ht.ne' hr.ne'] at g
  rw [Real.log_div one_ne_zero hr.ne',Real.log_one] at f
  have hp : 0 ≤ (m:ℝ)-1-n := by
    have he : (n:ℝ)+1 ≤ m := by exact_mod_cast hm
    linarith
  have hl : (1 + (m:ℝ)*(R-1) - (n:ℝ)*(t-1))/R ≤ (R^m/t^n)/R := by
    rw [sub_div,add_div,mul_sub,mul_one,sub_div,mul_sub,mul_one,sub_div,
      mul_div_cancel_right₀ _ hr.ne']
    linarith only [h,mul_le_mul_of_nonneg_left g (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left f hp, show (m:ℝ)/R = m*(1/R) by ring,
      show (n:ℝ)/R = n*(1/R) by ring,show (n:ℝ)*t/R = n*(t/R) by ring]
  exact (div_le_div_iff_of_pos_right hr).mp hl
end P21481
