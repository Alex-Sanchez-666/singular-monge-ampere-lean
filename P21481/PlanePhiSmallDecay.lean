import P21481.PlaneGreenClassical
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


theorem plane_phi_small_dp {c y r : ℝ} (hc : 0 < c) (hy : 0 < y) (_hr : 0 < r)
    (hs : Real.sqrt (4*c*y) ≤ r) (p : ℝ) :
    |deriv (fun x => planePhi c r x y) p - deriv (planeK (r^2)) p| ≤
      4848*r*Real.sqrt (4*c*y)/(r+|p|)^4 := by
  have ht : 0 < 4*c*y := by positivity
  have hswap : (fun x => planePhi c r x y) =
      fun x => ∫ q, planeK (r^2) (x-q) * planeK (4*c*y) q := by
    funext x
    rw [← integral_sub_left_eq_self (fun q => planeK (r^2) (x-q) * planeK (4*c*y) q) volume x]
    simp only [sub_sub_cancel,planePhi,mul_comm]
  have he := planeK_derivative_error (Real.sqrt_pos.mpr ht) hs p
  rw [Real.sq_sqrt ht.le] at he
  rw [hswap]
  exact he

theorem plane_phi_small_decay {c y r : ℝ} (hc : 0 < c) (hy : 0 < y) (hr : 0 < r)
    (hs : Real.sqrt (4*c*y) ≤ r) (p : ℝ) :
    |deriv (fun x => planePhi c r x y) p| ≤ 4872*r^2/(r+|p|)^4 := by
  have he := plane_phi_small_dp hc hy hr hs p
  have hh := planeK_dp_decay hr p
  have h1 : 4848*r*Real.sqrt (4*c*y)/(r+|p|)^4 ≤ 4848*r*r/(r+|p|)^4 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)
  have ht := abs_sub_le (deriv (fun x => planePhi c r x y) p) (deriv (planeK (r^2)) p) 0
  rw [sub_zero,sub_zero] at ht
  refine (ht.trans (add_le_add (he.trans h1) hh)).trans_eq ?_
  ring

end
end P21481
