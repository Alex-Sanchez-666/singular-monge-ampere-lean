import P21481.PlaneKernelConvDP
import P21481.PlaneKernelSecondUniform
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeK_dpp_continuous {a : ℝ} (ha : 0 < a) :
    Continuous (deriv (deriv (planeK a))) := by
  rw [show deriv (deriv (planeK a)) = _ from funext (fun x => (planeK_dpp ha x).deriv)]
  exact Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity)

theorem planeK_conv_dpp {L r : ℝ} (hl : 0 < L) (hr : 0 < r) (p : ℝ) :
    HasDerivAt (deriv (fun x => ∫ q, planeK (L^2) (x-q) * planeK (r^2) q))
      (∫ q, deriv (deriv (planeK (L^2))) (p-q) * planeK (r^2) q) p := by
  let F := fun x q => deriv (planeK (L^2)) (x-q) * planeK (r^2) q
  let G := fun x q => deriv (deriv (planeK (L^2))) (x-q) * planeK (r^2) q
  have hj := planeK_integrable (pow_pos hr 2)
  have hc : Continuous (deriv (planeK (L^2))) :=
    continuous_iff_continuousAt.mpr fun x => (planeK_dpp (pow_pos hl 2) x).continuousAt
  have hd := planeK_dpp_continuous (pow_pos hl 2)
  have hf (t : ℝ) : AEStronglyMeasurable (F t) volume :=
    (hc.comp (continuous_const.sub continuous_id')).aestronglyMeasurable.mul hj.aestronglyMeasurable
  have hg : AEStronglyMeasurable (G p) volume :=
    (hd.comp (continuous_const.sub continuous_id')).aestronglyMeasurable.mul hj.aestronglyMeasurable
  have he : deriv (fun x => ∫ q, planeK (L^2) (x-q) * planeK (r^2) q) =
      fun x => ∫ q, F x q := funext fun x => (planeK_conv_dp hl hr x).2.deriv
  rw [he]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=G)
    univ_mem (Eventually.of_forall hf) (planeK_conv_dp hl hr p).1 hg ?_
    (hj.const_mul (72/L^3)) ?_).2
  · refine Eventually.of_forall fun q x _ => ?_
    unfold G
    rw [norm_mul,Real.norm_of_nonneg (planeK_pos (pow_pos hr 2) q).le]
    exact mul_le_mul_of_nonneg_right (planeK_dpp_uniform hl _) (planeK_pos (pow_pos hr 2) _).le
  refine Eventually.of_forall fun q x _ => ?_
  have hh := (planeK_dpp (pow_pos hl 2) (x-q)).differentiableAt.hasDerivAt
  simpa only [Function.comp_def,mul_one] using
    (hh.comp x ((hasDerivAt_id' x).sub_const q)).mul_const (planeK (r^2) q)

end
end P21481
