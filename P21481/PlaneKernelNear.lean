import P21481.PlaneKernelConvolution
import P21481.PlaneKernelHorizontal
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeK_near_translation {L : ℝ} (hl : 0 < L) {f : ℝ → ℝ}
    (hd : ∀ x, DifferentiableAt ℝ f x)
    (hb : ∀ x, ‖deriv f x‖ ≤ 100*L/(L+|x|)^3)
    (p q : ℝ) (hq : |q| ≤ (L+|p|)/2) :
    ‖f (p-q) - f p‖ ≤ 800*L/(L+|p|)^3 * |q| := by
  let S := Metric.closedBall p ((L+|p|)/2)
  have hs : Convex ℝ S := convex_closedBall _ _
  have hbound (x : ℝ) (hx : x ∈ S) : ‖deriv f x‖ ≤ 800*L/(L+|p|)^3 := by
    change x ∈ Metric.closedBall _ _ at hx
    rw [Metric.mem_closedBall,Real.dist_eq] at hx
    have hx' := abs_add_le (p-x) x
    rw [sub_add_cancel,abs_sub_comm] at hx'
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ L+|p|)
      (by linarith : L+|p| ≤ 2*(L+|x|)) 3
    refine (hb x).trans ?_
    field_simp
    nlinarith only [h]
  have h := hs.norm_image_sub_le_of_norm_deriv_le (fun x _ => hd x) hbound
    (Metric.mem_closedBall_self (by positivity : 0 ≤ (L+|p|)/2))
    (show p-q ∈ S by
      rw [Metric.mem_closedBall,Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg]
      exact hq)
  rwa [sub_right_comm,sub_self,zero_sub,norm_neg,Real.norm_eq_abs q] at h

end
end P21481
