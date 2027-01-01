import P21481.PlaneKernelDerivativeError
import P21481.PlanePhi
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planePhi_dp {c y r : ℝ} (hc : 0 < c) (hy : 0 < y) (hr : 0 < r) (p : ℝ) :
    DifferentiableAt ℝ (fun x => planePhi c r x y) p := by
  have h : 0 < 4*c*y := by positivity
  have hd := (planeK_conv_dp (Real.sqrt_pos.mpr h) hr p).2.differentiableAt
  rw [Real.sq_sqrt h.le] at hd
  exact hd

theorem planePhi_upper_dp {c y L P : ℝ} (hc : 0 < c) (hy : 0 < y)
    (hp : 1 < P) (hpl : P ≤ L) (he : L^2 = 4*c*y) (p : ℝ) :
    |deriv (fun x => planePhi c P x y - planePhi c 1 x y) p| ≤
      9696*L*P/(L+|p|)^4 := by
  have hp' := zero_lt_one.trans hp
  have hl := hp'.trans_le hpl
  have hh (r : ℝ) (hr : 0 < r) (hrp : r ≤ P) :
      |deriv (fun x => planePhi c r x y) p - deriv (planeK (L^2)) p| ≤ 4848*L*P/(L+|p|)^4 := by
    unfold planePhi
    rw [← he]
    exact (planeK_derivative_error hr (hrp.trans hpl) p).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrp (by positivity)) (by positivity))
  have h1 := hh P hp' le_rfl
  have h2 := hh 1 one_pos hp.le
  change |deriv ((fun x => planePhi c P x y) - (fun x => planePhi c 1 x y)) p| ≤ _
  rw [deriv_sub (planePhi_dp hc hy hp' p) (planePhi_dp hc hy one_pos p)]
  rw [show 9696*L*P/(L+|p|)^4 = 2*(4848*L*P/(L+|p|)^4) by ring]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

end
end P21481
