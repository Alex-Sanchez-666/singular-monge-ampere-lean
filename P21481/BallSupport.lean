import P21481.BallRadial
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Pow
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Set E} {H : E → ℝ} {F : E → E}


theorem ball_power_support (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a^(n+2)/((n:ℝ)+2) + a^(n+1)*(b-a) ≤ b^(n+2)/((n:ℝ)+2) := by
  rcases ha.eq_or_lt with rfl|hp
  · simp
    positivity
  have h := one_add_mul_le_pow (by linarith [div_nonneg hb hp.le] : -2 ≤ b/a-1) (n+2)
  rw [show 1+(b/a-1) = b/a by ring,div_pow,le_div_iff₀ (by positivity)] at h
  rw [show (1+((n+2:ℕ):ℝ)*(b/a-1))*a^(n+2) =
      a^(n+2)+((n:ℝ)+2)*a^(n+1)*(b-a) by
        rw [pow_succ a (n+1)]
        push_cast
        field_simp] at h
  rw [le_div_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith

theorem ballRank_support (n : ℕ) (y : E) : ballRank n y ∈ slopes X (ballInverse n) y := by
  intro z _
  rw [ballRank,inner_sub_right,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  have h := ball_power_support n (norm_nonneg y) (norm_nonneg z)
  rw [pow_succ ‖y‖ n] at h
  unfold ballInverse
  linarith [mul_le_mul_of_nonneg_left (real_inner_le_norm y z) (pow_nonneg (norm_nonneg y) n)]
end P21481
