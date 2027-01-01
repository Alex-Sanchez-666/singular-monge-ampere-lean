import P21481.PlaneHeightLog
namespace P21481

theorem plane_log_envelope {z C t : ℝ} (hz : 0 ≤ z) (hc : 1 ≤ C) (ht : 1 ≤ t)
    (hu : z ≤ C*t*Real.sqrt t) :
    4*z + z*|Real.log z| ≤ (1+C*(C+8))*t^2 := by
  have ht' : 0 < t := by linarith
  have hc' : 0 < C := by linarith
  have hs : 1 ≤ Real.sqrt t := by simpa using Real.sqrt_le_sqrt ht
  have hs' : 0 < Real.sqrt t := by linarith
  rcases le_total z 1 with h|h
  · have h1 : z*|Real.log z| ≤ 1 := by
      rcases hz.eq_or_lt with rfl|hp
      · simp
      rw [abs_of_nonpos (Real.log_nonpos hz h),← Real.log_inv]
      have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)) hp.le
      rw [mul_sub,mul_inv_cancel₀ hp.ne'] at hl
      linarith
    have h2 : 5 ≤ 1+C*(C+8) := by nlinarith
    exact (show 4*z + z*|Real.log z| ≤ 5 by linarith).trans
      (h2.trans (le_mul_of_one_le_right (by positivity) (by nlinarith)))
  have hp : 0 < z := by linarith
  have hl := Real.log_le_log hp hu
  rw [Real.log_mul (by positivity) hs'.ne',Real.log_mul hc'.ne' ht'.ne',
    show Real.log t = 2*Real.log (Real.sqrt t) by rw [Real.log_sqrt ht'.le]; ring] at hl
  have h1 : 4+|Real.log z| ≤ (C+8)*Real.sqrt t := by
    rw [abs_of_nonneg (Real.log_nonneg h)]
    nlinarith [Real.log_le_sub_one_of_pos hc',Real.log_le_sub_one_of_pos hs']
  rw [mul_comm 4,← mul_add]
  apply (mul_le_mul hu h1 (by positivity) (by positivity)).trans
  calc
    _ = C*(C+8)*t^2 := by
      nlinarith only [congrArg (fun x => C*(C+8)*t*x) (Real.sq_sqrt ht'.le)]
    _ ≤ _ := by nlinarith [sq_nonneg t]
end P21481
