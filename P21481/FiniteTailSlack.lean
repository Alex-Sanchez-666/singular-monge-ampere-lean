import P21481.CompactTestLimit
import P21481.BodyGainLimit
import P21481.BodyGainRank
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace P21481

theorem finite_tail_slack {a b M : ℝ≥0∞} (hab : a < b) (hf : M < ∞) :
    ∃ n : ℕ, 0 < n ∧ a + M * (n:ℝ≥0∞)⁻¹ < b := by
  have ht : Tendsto (fun n : ℕ => a + M * (n:ℝ≥0∞)⁻¹) atTop (𝓝 a) := by
    simpa using (ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr hf.ne)).const_add a
  exact ((eventually_gt_atTop 0).and (ht.eventually (Iio_mem_nhds hab))).exists

theorem scale_tail_le {n : ℕ} (hn : 0 < n) {m M : ℝ≥0∞} (h : (n:ℝ≥0∞) * m ≤ M) :
    m ≤ M * (n:ℝ≥0∞)⁻¹ := by
  have hp : (n:ℝ≥0∞) ≠ 0 := by positivity
  have h' := mul_le_mul_of_nonneg_right h (zero_le : (0:ℝ≥0∞) ≤ (n:ℝ≥0∞)⁻¹)
  rwa [mul_comm (n:ℝ≥0∞) m,mul_assoc,ENNReal.mul_inv_cancel hp (ENNReal.natCast_ne_top n),
    mul_one] at h'

end P21481
