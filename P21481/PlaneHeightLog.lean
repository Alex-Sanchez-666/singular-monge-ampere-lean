import P21481.PlaneArsinh
namespace P21481

theorem plane_arsinh_log {x : ℝ} (hx : 1 ≤ x) :
    |Real.arsinh x - Real.log x| ≤ Real.log 3 := by
  have hp : 0 < x := by linarith
  have hl : x ≤ Real.exp (Real.arsinh x) := by
    rw [Real.exp_arsinh]
    exact le_add_of_nonneg_right (by positivity)
  have hu : Real.exp (Real.arsinh x) ≤ 3*x := by
    rw [Real.exp_arsinh]
    have hs : Real.sqrt (1+x^2) ≤ 2*x := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · positivity
      nlinarith
    linarith
  have h := Real.log_le_log hp hl
  have h' := Real.log_le_log (Real.exp_pos _) hu
  rw [Real.log_exp] at h
  rw [Real.log_exp,Real.log_mul (by norm_num) hp.ne'] at h'
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith
end P21481
