import P21481.PlaneMomentLower
namespace P21481

theorem plane_moment_positive_model : 0 < planeA (fun u => u/2) 1 := by
  have h : Monotone (fun u : ℝ => u/2) := fun _ _ h => div_le_div_of_nonneg_right h (by norm_num)
  have hi := plane_kernel_envelope (P := 1) (M := 1) one_pos zero_le_one
    (f := fun u : ℝ => u/2) (by fun_prop) (by
      intro p
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_one]
      nlinarith [abs_nonneg p])
  have he := plane_moment_lower h one_pos hi.1
  linarith
end P21481
