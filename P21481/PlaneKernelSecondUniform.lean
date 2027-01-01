import P21481.PlaneKernelWidthSecond
import P21481.PlaneKernelUniform
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeK_dpp_uniform {L : ℝ} (hl : 0 < L) (x : ℝ) :
    ‖deriv (deriv (planeK (L^2))) x‖ ≤ 72/L^3 := by
  apply (mul_le_mul_iff_right₀ (mul_pos hl hl)).mp
  refine (planeK_dpp_width hl x).trans ?_
  exact (mul_le_mul_of_nonneg_left (planeK_uniform hl x) (by norm_num : (0:ℝ) ≤ 18)).trans_eq
    (by field_simp; norm_num)

end
end P21481
