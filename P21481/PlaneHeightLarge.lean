import P21481.PlaneHeightEstimate
namespace P21481

theorem plane_height_large {q Y : ℝ} (hy : 0 < Y) (hq : Y ≤ |q|) :
    |planeHeightPrimitive q Y - q * Real.log (Y/|q|)| ≤
      (2 + Real.log (|q|/Y)) * |q| := by
  have hp := hy.trans_le hq
  have h1 := mul_le_mul_of_nonneg_left (plane_arsinh_le (q/Y)) hy.le
  rw [abs_div,abs_of_pos hy,mul_div_cancel₀ _ hy.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left (plane_arsinh_le (Y/|q|)) hp.le
  rw [abs_of_pos (div_pos hy hp),mul_div_cancel₀ _ hp.ne'] at h2
  have hl := Real.log_nonneg ((one_le_div hy).mpr hq)
  unfold planeHeightPrimitive
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_add_le _ _) le_rfl).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hy,← abs_neg (Real.log (Y/|q|)),← Real.log_inv,inv_div,abs_of_nonneg hl]
  linarith
end P21481
