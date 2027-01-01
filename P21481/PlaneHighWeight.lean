import Mathlib.Analysis.SpecialFunctions.Pow.Real
import P21481.PlaneMomentGrowth
namespace P21481

theorem plane_high_weight {K L p y x : ℝ} (hk : 0 < K) (hl : 0 < L) (hy : 0 < y)
    (hx : |x| ≤ K*(L+|p|)^((9:ℝ)/8)) :
    |x/y| ^ 3 ≤ (K^((3:ℝ)/2)*L^((27:ℝ)/16)/y^((3:ℝ)/2))^2*((L+|p|)/L)^4 := by
  let t := (L+|p|)/L
  have ht : 1 ≤ t := (one_le_div hl).mpr (le_add_of_nonneg_right (abs_nonneg _))
  have ht' := zero_lt_one.trans_le ht
  rw [abs_div,abs_of_pos hy]
  apply (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hx hy.le) 3).trans
  have he : L+|p| = L*t := (mul_div_cancel₀ _ hl.ne').symm
  change _ ≤ _ * t^4
  rw [he,Real.mul_rpow hl.le ht'.le,div_pow,mul_pow,mul_pow,div_pow,mul_pow,
    ← Real.rpow_mul_natCast hl.le,← Real.rpow_mul_natCast ht'.le,
    ← Real.rpow_mul_natCast hk.le,← Real.rpow_mul_natCast hl.le,
    ← Real.rpow_mul_natCast hy.le]
  norm_num
  have hu : t^((27:ℝ)/8) ≤ t^4 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  calc
    _ ≤ K^3*(L^((27:ℝ)/8)*t^4)/y^3 := by gcongr
    _ = _ := by ring
end P21481
