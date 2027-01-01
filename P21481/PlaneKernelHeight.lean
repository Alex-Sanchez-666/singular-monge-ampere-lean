import P21481.PlaneKernelPDE
import P21481.PlaneKernelSecondBound
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

/-- Logarithmic width derivative in spatial coordinates. -/
def planeKD (L p : ℝ) := -planeK (L^2) p - p * deriv (planeK (L^2)) p

theorem planeKD_height {L c y : ℝ} (hc : 0 < c) (hy : 0 < y)
    (he : L^2 = 4*c*y) (p : ℝ) :
    planeKD L p = 2 * (y * deriv (fun t => planeK (4*c*t) p) y) := by
  have hp : 0 < p^2+4*c*y := by positivity
  have hr := Real.sqrt_pos.mpr hp
  rw [planeKD,he,(planeK_dp (by positivity : 0 < 4*c*y) p).deriv,
    (planeK_dy hc hy p).deriv,planeK]
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem planeKD_le {L : ℝ} (hl : 0 < L) (p : ℝ) :
    |planeKD L p| ≤ 2 * planeK (L^2) p := by
  have he : L^2 = 4 * (1:ℝ) * (L^2/4) := by ring
  have hy : 0 < L^2/4 := by positivity
  have hb := planeK_height_bound one_pos hy p
  rw [← he] at hb
  rw [planeKD_height one_pos hy he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

theorem planeKD_dp {L : ℝ} (hl : 0 < L) (p : ℝ) :
    HasDerivAt (planeKD L) (-2 * deriv (planeK (L^2)) p -
      p * deriv (deriv (planeK (L^2))) p) p := by
  have h := (planeK_dp (pow_pos hl 2) p).differentiableAt.hasDerivAt
  have h' := (planeK_dpp (pow_pos hl 2) p).differentiableAt.hasDerivAt
  unfold planeKD
  convert h.neg.sub ((hasDerivAt_id' p).mul h') using 1
  ring

theorem planeKD_dp_relative {L : ℝ} (hl : 0 < L) (p : ℝ) :
    L * ‖deriv (planeKD L) p‖ ≤ 24 * planeK (L^2) p := by
  rw [(planeKD_dp hl p).deriv]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hl.le).trans ?_
  rw [norm_mul,norm_mul,Real.norm_eq_abs p,Real.norm_eq_abs,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [planeK_dp_relative hl p,planeK_dpp_relative hl p]

end
end P21481
