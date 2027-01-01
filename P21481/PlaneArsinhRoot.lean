import P21481.PlaneGreenClassical
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

variable {U X Y : ℝ × ℝ → ℝ} {T : ℝ → ℝ → ℝ}


theorem plane_arsinh_root (x : ℝ) : |Real.arsinh x| ≤ 3*Real.sqrt |x| := by
  have he : |Real.arsinh x| = Real.arsinh |x| := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h,abs_of_nonneg (Real.arsinh_nonneg_iff.mpr h)]
    rw [abs_of_nonpos h,abs_of_nonpos (Real.arsinh_nonpos_iff.mpr h),Real.arsinh_neg]
  rw [he]
  let a := Real.arsinh |x|
  have ha : 0 ≤ a := Real.arsinh_nonneg_iff.mpr (abs_nonneg _)
  have h := Real.add_one_le_exp (a/2)
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [sq (Real.exp _),← Real.exp_add,add_halves] at hs
  have he' : Real.exp a = |x|+Real.sqrt (1+|x|^2) := Real.exp_arsinh _
  have ht : Real.sqrt (1+|x|^2) ≤ 1+|x| := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    nlinarith [abs_nonneg x]
  change a ≤ _
  nlinarith [Real.sq_sqrt (abs_nonneg x),abs_nonneg x,Real.sqrt_nonneg |x|]

theorem plane_arsinh_scale {q N s : ℝ} (hs : 0 < s) (hq : |q| ≤ N) :
    |Real.arsinh (q/s^2)| ≤ 3*Real.sqrt N/s := by
  apply (plane_arsinh_root _).trans
  rw [abs_div,abs_of_pos (pow_pos hs 2),Real.sqrt_div (abs_nonneg q),
    Real.sqrt_sq hs.le,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by gcongr) hs.le

end
end P21481
