import P21481.PlaneKernelWeighted
import P21481.PlaneKernelHeight
import P21481.PlaneKernelUniform
import P21481.PlaneKernelBound
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeK_linear_error {L r : ℝ} (hr : 0 < r) (hrl : r ≤ L) (p : ℝ) :
    |(∫ q, ((p-q) * deriv (planeK (L^2)) (p-q)) * planeK (r^2) q) -
      p * deriv (planeK (L^2)) p| ≤ 1616*L*r/(L+|p|)^3 := by
  have hl := hr.trans_le hrl
  let f := fun x => (1/2:ℝ)*(x*deriv (planeK (L^2)) x)
  have hd (x : ℝ) : HasDerivAt f ((1/2:ℝ)*(1*deriv (planeK (L^2)) x +
      x*deriv (deriv (planeK (L^2))) x)) x :=
    ((hasDerivAt_id' x).mul (planeK_dpp (pow_pos hl 2) x).differentiableAt.hasDerivAt).const_mul _
  have hf (x : ℝ) : |f x| ≤ 2 * planeK (L^2) x := by
    have h := planeKD_le hl x
    unfold planeKD at h
    rw [abs_le] at h ⊢
    unfold f
    constructor <;> linarith [planeK_pos (pow_pos hl 2) x]
  have hb (x : ℝ) : L * ‖deriv f x‖ ≤ 24 * planeK (L^2) x := by
    rw [(hd x).deriv,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),one_mul,← mul_assoc]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
    rw [norm_mul,Real.norm_eq_abs x]
    linarith [planeK_dp_relative hl x,planeK_dpp_relative hl x,planeK_pos (pow_pos hl 2) x]
  have h := planeK_weighted_error hr hrl (fun x => (hd x).differentiableAt) hf hb p
  unfold f at h
  simp_rw [mul_assoc (1/2:ℝ),integral_const_mul,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)] at h
  rw [show 1616*L*r/(L+|p|)^3 = 2*(808*L*r/(L+|p|)^3) by ring]
  linarith only [h]

end
end P21481
