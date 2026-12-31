import P21481.HeightIteration
open Real
namespace P21481

theorem loss_exponent {A b γ : ℝ} (hA : 1 < A) (hb : 0 < b) (hb' : b < 1)
    (hg : 0 < γ) :
    let ξ := min (γ/2) (-log b / log A)
    0 < ξ ∧ ξ < γ ∧ b * A^ξ ≤ 1 := by
  intro ξ
  have ha := zero_lt_one.trans hA
  have hl := Real.log_pos hA
  have hn := Real.log_neg hb hb'
  refine ⟨lt_min (by positivity) (div_pos (by linarith) hl),
    lt_of_le_of_lt (min_le_left _ _) (by linarith),?_⟩
  have hh : ξ * log A ≤ -log b := (le_div_iff₀ hl).mp (min_le_right _ _)
  apply (Real.log_le_log_iff (by positivity) one_pos).mp
  rw [Real.log_mul hb.ne' (by positivity),Real.log_rpow ha,Real.log_one]
  linarith

theorem geometric_loss {A b γ ξ t : ℝ} (ha : 0 < A) (hb : 0 < b)
    (ht : 0 < t) (hl : b * A^ξ ≤ 1) (n : ℕ) :
    b^n * (A^n*t)^γ ≤ t^ξ * (A^n*t)^(γ-ξ) := by
  have h := pow_le_one₀ (by positivity) hl (n := n)
  rw [mul_pow,← Real.rpow_mul_natCast ha.le,mul_comm ξ,Real.rpow_natCast_mul ha.le] at h
  rw [Real.rpow_sub (by positivity : 0 < A^n*t),← mul_div_assoc,
    le_div_iff₀ (by positivity : 0 < (A^n*t)^ξ),mul_right_comm (b^n),
    Real.mul_rpow (by positivity : 0 ≤ A^n) ht.le,← mul_assoc (b^n)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) h) (by positivity)

end P21481
