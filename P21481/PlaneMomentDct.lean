import P21481.PlaneSlopeMoment
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open Filter Topology MeasureTheory
namespace P21481

theorem plane_moment_dct {Q : ℝ → ℝ → ℝ}
    (hc : ∀ R, Continuous (Q R))
    (hb : ∀ᶠ R in atTop, ∀ u, |Q R u| ≤ 8*(1+|u|)^2)
    (hl : ∀ u, Tendsto (fun R => Q R u) atTop (𝓝 (u/2))) :
    Tendsto (fun R => planeA (Q R) 1) atTop (𝓝 (planeA (fun u => u/2) 1)) := by
  unfold planeA
  apply Tendsto.neg
  refine tendsto_integral_filter_of_dominated_convergence (fun p => 384*planeWeight 1 p)
    ?_ ?_ ((planeWeight_mass one_pos).1.const_mul 384) ?_
  · refine Eventually.of_forall fun R => ?_
    exact ((measurable_deriv _).mul (hc R).measurable).aestronglyMeasurable
  · filter_upwards [hb] with R h
    refine Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs,abs_mul]
    apply (mul_le_mul (planeK_dp_decay one_pos p) (h p) (abs_nonneg _) (by positivity)).trans
    unfold planeWeight
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (planeK_lower_bound one_pos p) (by positivity : 0 ≤ 1+|p|))
      (by norm_num : (0:ℝ) ≤ 384))
    exact le_of_eq (by field_simp; ring)
  exact Eventually.of_forall fun p => tendsto_const_nhds.mul (hl p)
end P21481
