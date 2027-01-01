import P21481.PlanePhi
import P21481.PlaneKernelWeighted
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

theorem planePhi_height_le {c y r : ℝ} (hc : 0 < c) (hy : 0 < y)
    (hr : 0 < r) (p : ℝ) :
    y * |deriv (planePhi c r p) y| ≤ planePhi c r p y := by
  have h := planeK_integrable (pow_pos hr 2)
  have ht : 0 < 4*c*y := by positivity
  have hh : Continuous (planeK (4*c*y)) :=
    continuous_iff_continuousAt.mpr fun x => (planeK_dp ht x).continuousAt
  have hi : Integrable (fun q => planeK (4*c*y) (p-q) * planeK (r^2) q) := by
    refine (h.const_mul (4/Real.sqrt (4*c*y))).mono'
      ((hh.comp (continuous_const.sub continuous_id')).aestronglyMeasurable.mul h.aestronglyMeasurable)
      (Eventually.of_forall fun q => ?_)
    have he := planeK_uniform (Real.sqrt_pos.mpr ht) (p-q)
    rw [Real.sq_sqrt ht.le] at he
    rw [Real.norm_eq_abs,abs_of_pos (mul_pos (planeK_pos ht _) (planeK_pos (pow_pos hr 2) _))]
    exact mul_le_mul_of_nonneg_right he (planeK_pos (pow_pos hr 2) _).le
  rw [(planePhi_dy hc hy hr p).deriv,← show ∀ x : ℝ, |y*x| = y*|x| from fun x => by rw [abs_mul,abs_of_pos hy],← integral_const_mul,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hi (Eventually.of_forall fun q => ?_)
  rw [← mul_assoc,Real.norm_eq_abs,abs_mul,abs_of_pos (planeK_pos (pow_pos hr 2) q)]
  exact mul_le_mul_of_nonneg_right (planeK_height_bound hc hy _) (planeK_pos (pow_pos hr 2) _).le

theorem planePhi_lower {c y r : ℝ} (hc : 0 < c) (hy : 0 < y)
    (hr : 0 < r) (hs : Real.sqrt (4*c*y) ≤ r) (p : ℝ) :
    |planePhi c r p y| + y * |deriv (planePhi c r p) y| ≤ 1624*r^2/(r+|p|)^3 := by
  have ht : 0 < 4*c*y := by positivity
  have he := planeK_weighted_approximation (Real.sqrt_pos.mpr ht) hs p
  rw [Real.sq_sqrt ht.le] at he
  have hswap : planePhi c r p y = ∫ q, planeK (r^2) (p-q) * planeK (4*c*y) q := by
    rw [← integral_sub_left_eq_self (fun q => planeK (r^2) (p-q) * planeK (4*c*y) q) volume p]
    simp only [sub_sub_cancel,planePhi,mul_comm]
  rw [← hswap] at he
  have hle : 808*r*Real.sqrt (4*c*y)/(r+|p|)^3 ≤ 808*r*r/(r+|p|)^3 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity)
  have hb := planePhi_height_le hc hy hr p
  have hz := (mul_nonneg hy.le (abs_nonneg _)).trans hb
  rw [abs_of_nonneg hz]
  refine (add_le_add ((sub_le_iff_le_add.mp ((le_abs_self _).trans (he.trans hle))).trans
    (add_le_add le_rfl (planeK_decay hr p))) (hb.trans
      ((sub_le_iff_le_add.mp ((le_abs_self _).trans (he.trans hle))).trans
        (add_le_add le_rfl (planeK_decay hr p))))).trans_eq ?_
  ring

end
end P21481
