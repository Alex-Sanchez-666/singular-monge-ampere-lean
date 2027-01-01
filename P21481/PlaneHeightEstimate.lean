import P21481.PlaneHeightLog
import P21481.PlaneHeightPrimitive
namespace P21481

theorem plane_height_estimate {q Y : ℝ} (hy : 0 < Y) (hq : |q| ≤ Y) :
    |planeHeightPrimitive q Y - q * Real.log (Y/|q|)| ≤ (1 + Real.log 3) * |q| := by
  by_cases hz : q = 0
  · simp [hz,planeHeightPrimitive]
  have hl := plane_arsinh_log ((one_le_div (abs_pos.mpr hz)).mpr hq)
  have ha := mul_le_mul_of_nonneg_left (plane_arsinh_le (q/Y)) hy.le
  rw [abs_div,abs_of_pos hy,mul_div_cancel₀ _ hy.ne'] at ha
  unfold planeHeightPrimitive
  rw [add_sub_assoc,← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos hy]
  nlinarith only [ha,mul_le_mul_of_nonneg_left hl (abs_nonneg q)]
end P21481
