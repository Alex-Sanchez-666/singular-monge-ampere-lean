import P21481.PlaneKernelConvDPP
import P21481.PlanePhi
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planePhi_dyy {c y r : ℝ} (hc : 0 < c) (hy : 0 < y) (hr : 0 < r) (p : ℝ) :
    HasDerivAt (deriv (planePhi c r p))
      (-(c/y) * ∫ q, deriv (deriv (planeK (4*c*y))) (p-q) * planeK (r^2) q) y := by
  let F := fun t q : ℝ => deriv (fun z => planeK (4*c*z) (p-q)) t * planeK (r^2) q
  let G := fun t q : ℝ => -(c/t) * (deriv (deriv (planeK (4*c*t))) (p-q) * planeK (r^2) q)
  have hj := planeK_integrable (pow_pos hr 2)
  have hf (t : ℝ) (ht : 0 < t) : AEStronglyMeasurable (F t) volume := by
    have h : Continuous (fun q => deriv (fun z => planeK (4*c*z) (p-q)) t) := by
      simp_rw [fun x => (planeK_dy hc ht x).deriv]
      exact Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity)
    exact h.aestronglyMeasurable.mul hj.aestronglyMeasurable
  have hg : AEStronglyMeasurable (G y) volume := by
    have hd := planeK_dpp_continuous (by positivity : 0 < 4*c*y)
    exact ((hd.comp (continuous_const.sub continuous_id')).aestronglyMeasurable.mul
      hj.aestronglyMeasurable).const_mul _
  have hi : Integrable (F y) := by
    refine (hj.const_mul (4/Real.sqrt (4*c*(y/2))/(y/2))).mono' (hf y hy)
      (Eventually.of_forall fun q => ?_)
    unfold F
    rw [norm_mul,Real.norm_of_nonneg (planeK_pos (pow_pos hr 2) q).le]
    exact mul_le_mul_of_nonneg_right (planeK_height_uniform hc hy (by linarith : y/2 < y) _)
      (planeK_pos (pow_pos hr 2) _).le
  refine HasDerivAt.congr_of_eventuallyEq (f:=fun t => ∫ q, F t q) ?_ ?_
  · rw [← integral_const_mul]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=G)
      (lt_mem_nhds (by linarith : y/2 < y)) ((lt_mem_nhds hy).mono hf) hi hg ?_
      (hj.const_mul ((c/(y/2)) * (72/Real.sqrt (4*c*(y/2))^3))) ?_).2
    · refine Eventually.of_forall fun q t ht => ?_
      change y/2 < t at ht
      have ht' : 0 < t := by linarith
      have hp : 0 < 4*c*t := by positivity
      have hd := planeK_dpp_uniform (Real.sqrt_pos.mpr hp) (p-q)
      rw [Real.sq_sqrt hp.le] at hd
      have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht.le (by positivity : 0 ≤ 4*c))
      unfold G
      rw [norm_mul,norm_mul,norm_neg,Real.norm_of_nonneg (by positivity : 0 ≤ c/t),
        Real.norm_of_nonneg (planeK_pos (pow_pos hr 2) q).le,← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (planeK_pos (pow_pos hr 2) _).le
      exact mul_le_mul (div_le_div_of_nonneg_left hc.le (by positivity) ht.le)
        (hd.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_left₀ (by positivity) hs 3))) (norm_nonneg _) (by positivity)
    refine Eventually.of_forall fun q t ht => ?_
    have ht' : 0 < t := lt_trans (by positivity : 0 < y/2) ht
    have h := (planeK_dyy hc ht' (p-q)).differentiableAt.hasDerivAt
    have he := eq_neg_of_add_eq_zero_left (planeK_equation hc ht' (p-q))
    rw [he,← neg_mul] at h
    unfold F G
    rw [← mul_assoc]
    exact h.mul_const _
  filter_upwards [lt_mem_nhds hy] with t ht
  exact (planePhi_dy hc ht hr p).deriv

theorem planePhi_equation {c y r : ℝ} (hc : 0 < c) (hy : 0 < y) (hr : 0 < r) (p : ℝ) :
    deriv (deriv (planePhi c r p)) y +
      c/y * deriv (deriv (fun x => planePhi c r x y)) p = 0 := by
  have hp : 0 < 4*c*y := by positivity
  have h := planeK_conv_dpp (Real.sqrt_pos.mpr hp) hr p
  rw [Real.sq_sqrt hp.le] at h
  rw [(planePhi_dyy hc hy hr p).deriv]
  unfold planePhi
  rw [h.deriv,neg_mul,neg_add_cancel]

end
end P21481
