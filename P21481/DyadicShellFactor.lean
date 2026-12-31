import P21481.Radial
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


theorem dyadic_shell_factor {k d : ℕ} (hk : k + 2 ≤ d) {c : ℝ} (hc : 0 ≤ c)
    (n : ℕ) (B : ℝ≥0∞) :
    ENNReal.ofReal (c / ((2:ℝ)^n)^(d-1)) * (ENNReal.ofReal (((2:ℝ)^n)^k) * B)
      ≤ (ENNReal.ofReal c * B) * ENNReal.ofReal (1/2)^n := by
  have h : c / ((2:ℝ)^n)^(d-1) * ((2:ℝ)^n)^k ≤ c * (1/2)^n := by
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,← pow_succ]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (by omega)) hc
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),mul_right_comm _ B,
    ← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2),← ENNReal.ofReal_mul hc]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h) bot_le
end P21481
