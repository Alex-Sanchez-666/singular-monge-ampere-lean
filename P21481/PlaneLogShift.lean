import P21481.PlaneHeightLarge
namespace P21481

theorem plane_log_shift {q B Y : ℝ} (hb : 0 < B) (hy : B ≤ Y) :
    |planeHeightPrimitive q Y - q * Real.log (Y/B)| ≤
      4*|q| + |q| *|Real.log (|q|/B)| := by
  have hp := hb.trans_le hy
  by_cases hz : q = 0
  · simp [hz,planeHeightPrimitive]
  have hq := abs_pos.mpr hz
  rcases le_total |q| Y with h|h
  · have h1 := plane_height_estimate hp h
    have he : Real.log (Y/B) = Real.log (Y/|q|) + Real.log (|q|/B) := by
      rw [Real.log_div hp.ne' hb.ne', Real.log_div hp.ne' hq.ne',
        Real.log_div hq.ne' hb.ne']
      ring
    rw [he,mul_add,← sub_sub]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add (h1.trans (mul_le_mul_of_nonneg_right
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]) hq.le)) le_rfl
  have h1 := mul_le_mul_of_nonneg_left (plane_arsinh_le (q/Y)) hp.le
  rw [abs_div,abs_of_pos hp,mul_div_cancel₀ _ hp.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left (plane_arsinh_le (Y/|q|)) hq.le
  rw [abs_of_pos (div_pos hp hq),mul_div_cancel₀ _ hq.ne'] at h2
  unfold planeHeightPrimitive
  apply (abs_sub _ _).trans
  apply add_le_add
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos hp]
    linarith
  rw [abs_mul,abs_of_nonneg (Real.log_nonneg ((one_le_div hb).mpr hy))]
  exact mul_le_mul_of_nonneg_left ((Real.log_le_log (by positivity)
    (div_le_div_of_nonneg_right h hb.le)).trans (le_abs_self _)) hq.le
end P21481
