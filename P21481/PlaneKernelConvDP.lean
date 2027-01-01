import Mathlib.Analysis.Calculus.ParametricIntegral
import P21481.PlaneKernelWeighted
import P21481.PlaneKernelHeight
import P21481.PlaneKernelUniform
import P21481.PlaneKernelBound
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planeK_conv_dp {L r : ℝ} (hl : 0 < L) (hr : 0 < r) (p : ℝ) :
    Integrable (fun q => deriv (planeK (L^2)) (p-q) * planeK (r^2) q) ∧
    HasDerivAt (fun x => ∫ q, planeK (L^2) (x-q) * planeK (r^2) q)
      (∫ q, deriv (planeK (L^2)) (p-q) * planeK (r^2) q) p := by
  let F := fun x q => planeK (L^2) (x-q) * planeK (r^2) q
  let G := fun x q => deriv (planeK (L^2)) (x-q) * planeK (r^2) q
  have hj := planeK_integrable (pow_pos hr 2)
  have hc : Continuous (planeK (L^2)) :=
    continuous_iff_continuousAt.mpr fun x => (planeK_dp (pow_pos hl 2) x).continuousAt
  have hd : Continuous (deriv (planeK (L^2))) :=
    continuous_iff_continuousAt.mpr fun x => (planeK_dpp (pow_pos hl 2) x).continuousAt
  have hf (t : ℝ) : AEStronglyMeasurable (F t) volume :=
    (hc.comp (continuous_const.sub continuous_id')).aestronglyMeasurable.mul hj.aestronglyMeasurable
  have hg : AEStronglyMeasurable (G p) volume :=
    (hd.comp (continuous_const.sub continuous_id')).aestronglyMeasurable.mul hj.aestronglyMeasurable
  have hi : Integrable (F p) := by
    refine (hj.const_mul (4/L)).mono' (hf p) (Eventually.of_forall fun q => ?_)
    unfold F
    rw [Real.norm_eq_abs,abs_of_pos (mul_pos (planeK_pos (pow_pos hl 2) _) (planeK_pos (pow_pos hr 2) _))]
    exact mul_le_mul_of_nonneg_right (planeK_uniform hl _) (planeK_pos (pow_pos hr 2) _).le
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=G)
    univ_mem (Eventually.of_forall hf) hi hg ?_ (hj.const_mul (3/(2*L^2))) ?_
  · refine Eventually.of_forall fun q x _ => ?_
    unfold G
    rw [norm_mul,Real.norm_of_nonneg (planeK_pos (pow_pos hr 2) q).le]
    exact mul_le_mul_of_nonneg_right (planeK_dp_bound (pow_pos hl 2) _) (planeK_pos (pow_pos hr 2) _).le
  refine Eventually.of_forall fun q x _ => ?_
  have hh := (planeK_dp (pow_pos hl 2) (x-q)).differentiableAt.hasDerivAt
  simpa only [Function.comp_def,mul_one] using
    (hh.comp x ((hasDerivAt_id' x).sub_const q)).mul_const (planeK (r^2) q)

end
end P21481
