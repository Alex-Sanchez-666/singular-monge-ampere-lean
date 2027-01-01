import P21481.PlaneMaximizerGrowth
namespace P21481

theorem plane_inverse_comparison {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (h : PlaneCoordinates U X Y T) (hn : ∀ x, 0 ≤ U (x,0))
    {s p y Q B : ℝ} (hs : 0 < s) (hp : 2*|p| ≤ s)
    (hq : T s 0 ≤ Q) (hr : -T (-s) 0 ≤ Q)
    (hu : U (0,y) ≤ B*s) (hl : U (0,-y) ≤ B*s) :
    |T p y| ≤ 4*(Q+B) := by
  have h0 := plane_midpoint_comparison h p y
  have hb : s*|T p y| ≤ 2*U (T p y/2,0) + 2*s*Q := by
    rcases le_total 0 (T p y) with ht|ht
    · rw [abs_of_nonneg ht]
      have ha := h.support (T s 0) 0 (T p y/2) 0
      rw [h.inverse] at ha
      linarith only [ha,hn (T s 0),mul_le_mul_of_nonneg_left hq hs.le]
    rw [abs_of_nonpos ht]
    have ha := h.support (T (-s) 0) 0 (T p y/2) 0
    rw [h.inverse] at ha
    linarith only [ha,hn (T (-s) 0),mul_le_mul_of_nonneg_left hr hs.le]
  apply le_of_mul_le_mul_left _ hs
  linarith only [hb,h0,hu,hl,mul_le_mul_of_nonneg_right hp (abs_nonneg (T p y))]
end P21481
