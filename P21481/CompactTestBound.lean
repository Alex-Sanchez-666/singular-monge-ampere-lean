import P21481.EventualBodyMembership
import P21481.CompactTestLimit
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
open MeasureTheory Set Metric Filter Topology TopologicalSpace
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E]

theorem compact_test_bound {g : E → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    ∃ M : ℝ≥0∞, M ≠ ∞ ∧ ∀ x, ENNReal.ofReal (g x) ≤ M := by
  obtain ⟨b,hb⟩ := (show IsCompact (tsupport g) from hc).bddAbove_image hg.continuousOn
  refine ⟨ENNReal.ofReal b,ENNReal.ofReal_ne_top,?_⟩
  intro x
  by_cases hx : g x = 0
  · simp [hx]
  exact ENNReal.ofReal_le_ofReal (hb ⟨x,subset_closure (show x ∈ Function.support g from hx),rfl⟩)

end P21481
