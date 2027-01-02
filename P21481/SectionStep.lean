import P21481.SectionPairSecondTest
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481

noncomputable def sectionStep (r : ℝ) (i : ℕ) : ℝ := r/2 * (9/10:ℝ)^i

theorem section_step_inside {r : ℝ} (hr : 0 < r) (i : ℕ) :
    0 < sectionStep r i ∧ sectionStep r i < r := by
  unfold sectionStep
  exact ⟨by positivity,(mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))).trans_lt (half_lt_self hr)⟩

theorem section_step_summable (r : ℝ) : Summable (sectionStep r) :=
  (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num)).mul_left (r/2)

theorem section_quotient_summable (C r : ℝ) :
    Summable (fun i : ℕ => 4 * (C * Real.sqrt (1/2)^i) / (sectionStep r i)^2) := by
  have hq : Real.sqrt (1/2) / (9/10)^2 < 1 := by
    rw [div_lt_one (by norm_num),Real.sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  have hg := summable_geometric_of_lt_one (by positivity) hq
  convert hg.mul_left (4*C/(r/2)^2) using 1
  ext i
  unfold sectionStep
  rw [div_pow (Real.sqrt (1/2)) ((9/10)^2) i,mul_pow,← pow_mul (9/10:ℝ) i 2,Nat.mul_comm i 2,pow_mul]
  ring
end P21481
