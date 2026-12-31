import P21481.ProjectedTestSqueeze
open Filter Topology
open scoped ENNReal
namespace P21481

theorem half_double_limit {f : ℕ → ℝ≥0∞} {a : ℝ≥0∞}
    (h : Tendsto (fun i => 2 * f i) atTop (𝓝 a)) :
    Tendsto f atTop (𝓝 ((2:ℝ≥0∞)⁻¹ * a)) := by
  have ht := ENNReal.Tendsto.const_mul (a:=(2:ℝ≥0∞)⁻¹) h (Or.inr (by norm_num))
  simpa only [← mul_assoc,ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by norm_num),one_mul] using ht
end P21481
