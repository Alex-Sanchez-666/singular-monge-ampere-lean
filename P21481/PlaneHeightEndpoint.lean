import P21481.PlaneHeightPrimitive
import P21481.PlaneArsinhRoot
open Filter Topology Set
namespace P21481

theorem plane_height_continuous (q : ℝ) (y : ℝ) (hy : 0 ≤ y) :
    ContinuousAt (planeHeightPrimitive q) y := by
  rcases hy.eq_or_lt with rfl|hp
  · have ht : Tendsto (fun t : ℝ => 3 * Real.sqrt |q| * Real.sqrt |t|) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ => 3 * Real.sqrt |q| * Real.sqrt |t|) by
        fun_prop).continuousAt (x := 0) |>.tendsto
    have hb : ContinuousAt (fun t : ℝ => t * Real.arsinh (q/t)) 0 := by
      rw [ContinuousAt,zero_mul]
      apply squeeze_zero_norm _ ht
      intro t
      rw [Real.norm_eq_abs,abs_mul]
      by_cases hz : t = 0
      · simp [hz]
      apply (mul_le_mul_of_nonneg_left (plane_arsinh_root _) (abs_nonneg t)).trans
      rw [abs_div,Real.sqrt_div (abs_nonneg q)]
      have hp := Real.sqrt_pos.mpr (abs_pos.mpr hz)
      apply le_of_eq
      rw [← mul_div_assoc,← mul_div_assoc,div_eq_iff hp.ne']
      nlinarith only [congrArg (fun x => 3 * Real.sqrt |q| * x) (Real.sq_sqrt (abs_nonneg t))]
    exact hb.add (continuousAt_const.mul
      (Real.continuous_arsinh.continuousAt.comp (continuousAt_id.div_const |q|)))
  exact (plane_height_deriv q hp).continuousAt
end P21481
