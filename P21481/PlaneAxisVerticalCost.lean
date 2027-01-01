import P21481.PlaneMaximizerGrowth
namespace P21481

theorem plane_axis_vertical_cost {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (h : PlaneCoordinates U X Y T) (hz : U (0,0) = 0)
    {D : ℝ} (hd : 0 ≤ D) (hv : ∀ x y : ℝ, |Y (x,y)|^16 ≤ D*(1+|x|+|y|))
    {s y : ℝ} (hs : 1 ≤ s) (hy : |y| ≤ s^2) :
    U (0,y) ≤ (1+2*D)*s^((9:ℝ)/8)*s := by
  have hs' := zero_lt_one.trans_le hs
  have hb : |Y (0,y)| ≤ (1+2*D)*s^((1:ℝ)/8) := by
    apply le_of_pow_le_pow_left₀ (by decide : 16 ≠ 0) (by positivity)
    rw [mul_pow,← Real.rpow_mul_natCast hs'.le,show (1:ℝ)/8*(16:ℕ) = 2 by norm_num,
      Real.rpow_two]
    have h1 : 2*D ≤ (1+2*D)^16 :=
      (le_add_of_nonneg_left zero_le_one).trans (by
        simpa using pow_le_pow_right₀ (show 1 ≤ 1+2*D by linarith) (by decide : 1 ≤ 16))
    apply (hv 0 y).trans
    rw [abs_zero]
    apply le_trans _ (mul_le_mul_of_nonneg_right h1 (sq_nonneg s))
    have h2 : 1+0+|y| ≤ 2*s^2 := by nlinarith
    exact (mul_le_mul_of_nonneg_left h2 hd).trans_eq (by ring)
  have h0 := h.support 0 y 0 0
  rw [hz] at h0
  calc
    _ ≤ Y (0,y)*y := by linarith only [h0]
    _ ≤ |Y (0,y)| * |y| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ (1+2*D)*s^((1:ℝ)/8)*s^2 := by gcongr
    _ = _ := by
      rw [show (9:ℝ)/8 = 1/8+1 by norm_num,Real.rpow_add hs',Real.rpow_one]
      ring
end P21481
