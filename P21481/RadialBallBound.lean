import P21481.HalfBallSlopes
open Metric Set
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem radial_ball_bound {f : E → ℝ} (hc : ConvexOn ℝ univ f) (h0 : f 0 = 0)
    {M R : ℝ} (hr : 0 < R) (hm : 0 ≤ M) (hs : ∀ y ∈ sphere (0:E) R, f y ≤ M) :
    ∀ x ∈ ball (0:E) R, f x ≤ M := by
  intro x hx
  by_cases hz : x = 0
  · rwa [hz,h0]
  have hp := norm_pos_iff.mpr hz
  let a := ‖x‖/R
  let y := (R/‖x‖) • x
  have ha : 0 ≤ a := (div_pos hp hr).le
  have ha' : a ≤ 1 := (div_le_one hr).mpr (mem_ball_zero_iff.mp hx).le
  have hy : y ∈ sphere (0:E) R := by
    rw [mem_sphere,dist_zero_right]
    unfold y
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hp.ne']
  have he : a • y = x := by
    unfold a y
    rw [smul_smul,div_mul_div_cancel₀ hr.ne',div_self hp.ne',one_smul]
  have h := hc.2 (mem_univ y) (mem_univ (0:E)) ha (sub_nonneg.mpr ha') (by ring)
  rw [he,smul_zero,add_zero,h0,smul_eq_mul,smul_eq_mul,mul_zero,add_zero] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (hs _ hy) ha).trans (mul_le_of_le_one_left hm ha'))

end P21481
