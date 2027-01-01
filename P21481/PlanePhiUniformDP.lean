import P21481.PlaneGreenClassical
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


theorem plane_phi_uniform_dp {c r y : ℝ} (hc : 0 < c) (hr : 0 < r) (hy : 0 < y) (p : ℝ) :
    |deriv (fun x => planePhi c r x y) p| ≤ 3/(2*r^2) := by
  have ht : 0 < 4*c*y := by positivity
  have hswap : (fun x => planePhi c r x y) =
      fun x => ∫ q, planeK (r^2) (x-q) * planeK (4*c*y) q := by
    funext x
    rw [← integral_sub_left_eq_self (fun q => planeK (r^2) (x-q) * planeK (4*c*y) q) volume x]
    simp only [sub_sub_cancel,planePhi,mul_comm]
  have he := (planeK_conv_dp hr (Real.sqrt_pos.mpr ht) p).2.deriv
  rw [Real.sq_sqrt ht.le] at he
  rw [hswap,he,← Real.norm_eq_abs]
  have hi := (planeK_integrable ht).const_mul (3/(2*r^2))
  apply le_trans (norm_integral_le_of_norm_le hi ?_)
  · rw [integral_const_mul,planeK_mass ht,mul_one]
  apply Eventually.of_forall
  intro q
  rw [norm_mul,Real.norm_of_nonneg (planeK_pos ht q).le]
  exact mul_le_mul_of_nonneg_right (planeK_dp_bound (pow_pos hr 2) _) (planeK_pos ht q).le

theorem plane_row_uniform_dp {c P y : ℝ} (hc : 0 < c) (hp : 1 < P) (hy : 0 < y) (p : ℝ) :
    |deriv (planeRow c P y) p| ≤ 3/(2*P^2)+3/(2*(1:ℝ)^2) := by
  have hP := zero_lt_one.trans hp
  have hh : deriv (planeRow c P y) p = _ :=
    deriv_sub (planePhi_dp hc hy hP p) (planePhi_dp hc hy one_pos p)
  rw [hh]
  exact (abs_sub _ _).trans (add_le_add (plane_phi_uniform_dp hc hP hy p)
    (plane_phi_uniform_dp hc one_pos hy p))

end
end P21481
