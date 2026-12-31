import P21481.HeightWindowBounds
namespace P21481

theorem narrow_window {P : ℝ → ℝ} {b q : ℝ} (hb : 1 ≤ b)
    (hs : ∀ t > 0, P (t*2) ≤ b * P t) {t : ℝ} (ht : 0 < t)
    (hp : 0 < P t) (hq : 0 < q) (hsmall : q ≤ 1/4)
    {N : ℕ} (hbN : b^N ≤ 1+q) (hc : (1-q) * P t ≤ P (t * 2^N))
    (j : ℕ) (hj : j ≤ N) :
    (1-2*q) * P t ≤ P (t * 2^j) ∧ P (t * 2^j) ≤ (1+q) * P t := by
  obtain ⟨hl,hu⟩ := height_window_bounds hb hs ht hp (by linarith) hc j hj
  refine ⟨?_,hu.trans (mul_le_mul_of_nonneg_right hbN hp.le)⟩
  apply le_of_mul_le_mul_left _ (show 0 < b^N by
    have : 0 < b := by linarith
    positivity)
  refine le_trans (mul_le_mul_of_nonneg_right hbN (mul_nonneg (by linarith) hp.le)) ?_
  rw [← mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg q]) hp.le) hl

theorem narrow_ratio {x y z q : ℝ} (hx : 0 < x) (hq : 0 < q) (hsmall : q ≤ 1/4)
    (hy : (1-2*q)*x ≤ y ∧ y ≤ (1+q)*x) (hz : (1-2*q)*x ≤ z ∧ z ≤ (1+q)*x) :
    |y/z - 1| ≤ 6*q := by
  have hzx : x/2 ≤ z := by nlinarith [hz.1]
  have hp : 0 < z := by linarith
  rw [div_sub_one hp.ne', abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_le]
  constructor <;> nlinarith [hy.1,hy.2,hz.1,hz.2]

end P21481
