import P21481.PlaneGreenOfEquation
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Arsinh
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem plane_arsinh_deriv {f : ℝ → ℝ} {p u y : ℝ} (hy : y ≠ 0) (hf : HasDerivAt f u p) :
    HasDerivAt (fun x => Real.arsinh (f x / |y|)) (u / Real.sqrt (f p ^ 2 + y^2)) p := by
  have h := (hf.div_const |y|).arsinh
  have he : 1+(f p / |y|)^2 = (f p ^ 2 + y^2)/|y|^2 := by
    rw [div_pow,sq_abs]
    field_simp
    ring
  apply h.congr_deriv
  rw [smul_eq_mul,he,Real.sqrt_div (by positivity),Real.sqrt_sq (abs_nonneg _)]
  field_simp

theorem plane_arsinh_le (x : ℝ) : |Real.arsinh x| ≤ |x| := by
  have hb (t : ℝ) (_ : t ∈ (univ : Set ℝ)) : ‖deriv Real.arsinh t‖ ≤ 1 := by
    rw [(Real.hasDerivAt_arsinh t).deriv,Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by
      simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1+t^2 by nlinarith))
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (Real.hasDerivAt_arsinh t).differentiableAt) hb (mem_univ 0) (mem_univ x)
  simpa [Real.norm_eq_abs] using h

end
end P21481
