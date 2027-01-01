import P21481.PlaneKernelConvolution
import P21481.PlaneKernelHorizontal
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeK_decay {L : ℝ} (hl : 0 < L) (p : ℝ) :
    planeK (L^2) p ≤ 4*L^2/(L+|p|)^3 := by
  let t := Real.sqrt (p^2+L^2)
  have ht : 0 < t := by unfold t; positivity
  have he : t^2 = p^2+L^2 := Real.sq_sqrt (by positivity)
  have hp : |p| ≤ t := by nlinarith [sq_abs p,sq_nonneg L]
  have hL : L ≤ t := by nlinarith [sq_nonneg p]
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ L+|p|) (by linarith : L+|p| ≤ 2*t) 3
  change L^2/(2*t^3) ≤ _
  field_simp
  nlinarith only [h]

theorem planeK_dp_relative {L : ℝ} (hl : 0 < L) (p : ℝ) :
    L * ‖deriv (planeK (L^2)) p‖ ≤ 3 * planeK (L^2) p := by
  have ht : 0 < p^2+L^2 := by positivity
  have hr := Real.sqrt_pos.mpr ht
  rw [(planeK_dp (pow_pos hl 2) p).deriv,Real.norm_eq_abs,abs_div,abs_mul,abs_mul,
    abs_neg,abs_of_pos (by norm_num : (0:ℝ)<3),abs_of_pos (pow_pos hl 2),
    abs_of_pos (by positivity : 0 < 2*Real.sqrt (p^2+L^2)^5),planeK]
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (L-|p|),sq_abs p,sq_nonneg p,sq_nonneg L]

end
end P21481
