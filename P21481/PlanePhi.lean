import P21481.PlaneKernelUniform
import Mathlib.Analysis.Calculus.ParametricIntegral
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

def planePhi (c r p y : ℝ) := ∫ q, planeK (4*c*y) (p-q) * planeK (r^2) q

theorem planePhi_dy {c y r : ℝ} (hc : 0 < c) (hy : 0 < y) (hr : 0 < r) (p : ℝ) :
    HasDerivAt (planePhi c r p)
      (∫ q, deriv (fun z => planeK (4*c*z) (p-q)) y * planeK (r^2) q) y := by
  let F := fun t q : ℝ => planeK (4*c*t) (p-q) * planeK (r^2) q
  let G := fun t q : ℝ => deriv (fun z => planeK (4*c*z) (p-q)) t * planeK (r^2) q
  have hj := planeK_integrable (pow_pos hr 2)
  have hf (t : ℝ) (ht : 0 < t) : AEStronglyMeasurable (F t) volume := by
    have h : Continuous (planeK (4*c*t)) :=
      continuous_iff_continuousAt.mpr fun x => (planeK_dp (by positivity) x).continuousAt
    exact (h.comp (continuous_const.sub continuous_id')).aestronglyMeasurable.mul hj.aestronglyMeasurable
  have hg : AEStronglyMeasurable (G y) volume := by
    have h : Continuous (fun q => deriv (fun z => planeK (4*c*z) (p-q)) y) := by
      simp_rw [fun x => (planeK_dy hc hy x).deriv]
      exact Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity)
    exact h.aestronglyMeasurable.mul hj.aestronglyMeasurable
  have hi : Integrable (F y) := by
    have h : 0 < 4*c*y := by positivity
    refine (hj.const_mul (4/Real.sqrt (4*c*y))).mono' (hf y hy) (Eventually.of_forall fun q => ?_)
    have he := planeK_uniform (Real.sqrt_pos.mpr h) (p-q)
    rw [Real.sq_sqrt h.le] at he
    unfold F
    rw [Real.norm_eq_abs,abs_of_pos (mul_pos (planeK_pos h _) (planeK_pos (pow_pos hr 2) _))]
    exact mul_le_mul_of_nonneg_right he (planeK_pos (pow_pos hr 2) _).le
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=G)
    (lt_mem_nhds (show y/2 < y by linarith)) ((lt_mem_nhds hy).mono hf) hi hg ?_
    (hj.const_mul (4/Real.sqrt (4*c*(y/2))/(y/2))) ?_).2
  · refine Eventually.of_forall fun q t ht => ?_
    unfold G
    rw [norm_mul,Real.norm_of_nonneg (planeK_pos (pow_pos hr 2) q).le]
    exact mul_le_mul_of_nonneg_right (planeK_height_uniform hc hy ht _) (planeK_pos (pow_pos hr 2) _).le
  refine Eventually.of_forall fun q t ht => ?_
  have ht' : 0 < t := lt_trans (by positivity : 0 < y/2) ht
  exact ((planeK_dy hc ht' (p-q)).differentiableAt.hasDerivAt).mul_const _

end
end P21481
