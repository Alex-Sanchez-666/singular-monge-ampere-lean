import P21481.PlaneKernelWidthSecond
import P21481.PlaneKernelWeighted
import P21481.PlaneKernelHeight
import P21481.PlaneKernelUniform
import P21481.PlaneKernelBound
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeK_dp_width_error {L r : ℝ} (hr : 0 < r) (hrl : r ≤ L) (p : ℝ) :
    L * |(∫ q, deriv (planeK (L^2)) (p-q) * planeK (r^2) q) - deriv (planeK (L^2)) p| ≤
      1616*L*r/(L+|p|)^3 := by
  have hl := hr.trans_le hrl
  let f := fun x => (L/2)*deriv (planeK (L^2)) x
  have hd (x : ℝ) : HasDerivAt f ((L/2)*deriv (deriv (planeK (L^2))) x) x :=
    (planeK_dpp (pow_pos hl 2) x).differentiableAt.hasDerivAt.const_mul _
  have hf (x : ℝ) : |f x| ≤ 2 * planeK (L^2) x := by
    unfold f
    rw [abs_mul,abs_of_pos (by positivity : 0 < L/2),← Real.norm_eq_abs]
    linarith [planeK_dp_relative hl x,planeK_pos (pow_pos hl 2) x]
  have hb (x : ℝ) : L * ‖deriv f x‖ ≤ 24 * planeK (L^2) x := by
    rw [(hd x).deriv,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ L/2)]
    linarith [planeK_dpp_width hl x,planeK_pos (pow_pos hl 2) x]
  have h := planeK_weighted_error hr hrl (fun x => (hd x).differentiableAt) hf hb p
  unfold f at h
  simp_rw [mul_assoc (L/2),integral_const_mul,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < L/2)] at h
  rw [show 1616*L*r/(L+|p|)^3 = 2*(808*L*r/(L+|p|)^3) by ring]
  linarith only [h]

end
end P21481
