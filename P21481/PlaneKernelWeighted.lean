import P21481.PlaneKernelDecay
import P21481.PlaneKernelNear
import P21481.PlaneKernelFar
import P21481.PlaneKernelIntegrate
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeK_weighted_error {L r : ℝ} (hr : 0 < r) (hrl : r ≤ L) {f : ℝ → ℝ}
    (hd : ∀ x, DifferentiableAt ℝ f x) (hf : ∀ x, |f x| ≤ 2 * planeK (L^2) x)
    (hb : ∀ x, L * ‖deriv f x‖ ≤ 24 * planeK (L^2) x) (p : ℝ) :
    |(∫ q, f (p-q) * planeK (r^2) q) - f p| ≤ 808*L*r/(L+|p|)^3 := by
  have hl := hr.trans_le hrl
  have hf' (x : ℝ) : |f x| ≤ 8*L^2/(L+|x|)^3 := by
    exact ((hf x).trans (mul_le_mul_of_nonneg_left (planeK_decay hl x) (by norm_num))).trans_eq (by ring)
  have hb' (x : ℝ) : ‖deriv f x‖ ≤ 100*L/(L+|x|)^3 := by
    apply (mul_le_mul_iff_right₀ hl).mp
    refine (hb x).trans ((mul_le_mul_of_nonneg_left (planeK_decay hl x) (by norm_num)).trans ?_)
    field_simp
    norm_num
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  refine (planeK_integrate_translation hl hr hc p (800*L/(L+|p|)^3)
    (8*r^2/(L+|p|)^3) ?_).trans ?_
  · intro q
    rcases le_total |q| ((L+|p|)/2) with hq|hq
    · have h := planeK_near_translation hl hd hb' p q hq
      have hk := planeK_pos (pow_pos hr 2) q
      have hp := planeK_pos (pow_pos hl 2) (p-q)
      rw [norm_mul,Real.norm_of_nonneg hk.le,← mul_assoc]
      exact (mul_le_mul_of_nonneg_right h hk.le).trans (le_add_of_nonneg_right (by positivity))
    exact planeK_far_translation hl hr hf hf' p q hq
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hrl hr.le]

theorem planeK_weighted_approximation {L r : ℝ} (hr : 0 < r) (hrl : r ≤ L) (p : ℝ) :
    |(∫ q, planeK (L^2) (p-q) * planeK (r^2) q) - planeK (L^2) p| ≤
      808*L*r/(L+|p|)^3 := by
  have hl := hr.trans_le hrl
  refine planeK_weighted_error hr hrl (fun x => (planeK_dp (pow_pos hl 2) x).differentiableAt) ?_ ?_ p
  · intro x
    rw [abs_of_pos (planeK_pos (pow_pos hl 2) x)]
    linarith [planeK_pos (pow_pos hl 2) x]
  intro x
  exact (planeK_dp_relative hl x).trans (by linarith [planeK_pos (pow_pos hl 2) x])

end
end P21481
