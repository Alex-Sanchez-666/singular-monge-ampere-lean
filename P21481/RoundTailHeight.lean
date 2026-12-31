import P21481.ScalarSectionRadius
import P21481.BodyGainLimit
import P21481.JointLocalLimit
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem round_tail_height {d : ℕ} (hd : 0 < d) (r R δ : ℝ) :
    ∃ M : ℝ, δ ≤ M ∧ r * M ^ ((d:ℝ)+1)⁻¹ * R + R < M := by
  obtain ⟨s,hs⟩ := exists_gt (max (max 1 δ) (r*R + |R|))
  have hs1 : 1 ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans hs.le
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  have hl : s ≤ s^d := le_self_pow₀ hs1 hd.ne'
  have hδ : δ ≤ s := ((le_max_right _ _).trans (le_max_left _ _)).trans hs.le
  refine ⟨s^(d+1),hδ.trans (le_self_pow₀ hs1 (by omega)),?_⟩
  rw [show (d:ℝ)+1 = ↑(d+1:ℕ) by simp,Real.pow_rpow_inv_natCast hs0.le (by omega),pow_succ]
  have h := mul_lt_mul_of_pos_right (((le_max_right _ _).trans_lt hs).trans_le hl) hs0
  linarith [le_abs_self R,mul_le_mul_of_nonneg_left hs1 (abs_nonneg R)]

end P21481
