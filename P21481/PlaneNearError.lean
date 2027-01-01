import P21481.PlaneGreenClassical
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


theorem plane_arsinh_lipschitz (x t : ℝ) :
    |Real.arsinh x - Real.arsinh t| ≤ |x-t| := by
  have hb (u : ℝ) (_ : u ∈ (univ : Set ℝ)) : ‖deriv Real.arsinh u‖ ≤ 1 := by
    rw [(Real.hasDerivAt_arsinh u).deriv,Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by
      simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1+u^2 by nlinarith))
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun u _ => (Real.hasDerivAt_arsinh u).differentiableAt) hb (mem_univ t) (mem_univ x)
  simpa [Real.norm_eq_abs] using h

theorem plane_near_error {y : ℝ} (hy : 0 < y) (x t : ℝ) :
    |Real.arsinh (x/y) - (x-t)/y - Real.arsinh (t/y)| ≤ 2*|x-t|/y := by
  have h := plane_arsinh_lipschitz (x/y) (t/y)
  rw [← sub_div,abs_div,abs_of_pos hy] at h
  have h1 := abs_le.mp h
  have h2 := abs_le.mp (le_of_eq (show |(x-t)/y| = |x-t|/y by rw [abs_div,abs_of_pos hy]))
  rw [mul_div_assoc]
  exact abs_le.mpr (by constructor <;> linarith)

end
end P21481
