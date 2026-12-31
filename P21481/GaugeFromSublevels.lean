import Mathlib.Analysis.Convex.Gauge
import P21481.Views
open TopologicalSpace Metric Set Filter Topology
open scoped Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem gauge_from_sublevels {K : Set E} {x : E} {t β : ℝ} (ht : 0 ≤ t) (hb : 0 < β)
    (h : ∀ v : ℝ, 0 < v → (x ∈ v ^ β • K ↔ t ≤ v)) :
    t = gauge K x ^ β⁻¹ := by
  have hh (r : ℝ) (hr : 0 < r) : x ∈ r • K ↔ t ^ β ≤ r := by
    have he := h (r ^ β⁻¹) (by positivity)
    rw [← Real.rpow_mul hr.le, inv_mul_cancel₀ hb.ne', Real.rpow_one] at he
    rw [he, ← Real.rpow_le_rpow_iff ht (show 0 ≤ r ^ β⁻¹ by positivity) hb,
      ← Real.rpow_mul hr.le, inv_mul_cancel₀ hb.ne', Real.rpow_one]
  have hg : gauge K x = t ^ β := by
    by_cases ht0 : t = 0
    · subst t
      rw [Real.zero_rpow hb.ne']
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (gauge_nonneg _)
      rw [zero_add]
      exact gauge_le_of_mem hε.le ((hh ε hε).mpr (by rw [Real.zero_rpow hb.ne']; exact hε.le))
    have hp : 0 < t ^ β := Real.rpow_pos_of_pos (lt_of_le_of_ne ht (Ne.symm ht0)) _
    refine le_antisymm (gauge_le_of_mem hp.le ((hh _ hp).mpr le_rfl)) ?_
    unfold gauge
    exact le_csInf ⟨_,hp,(hh _ hp).mpr le_rfl⟩ fun r hr => (hh r hr.1).mp hr.2
  rw [hg, ← Real.rpow_mul ht, mul_inv_cancel₀ hb.ne', Real.rpow_one]

end P21481
