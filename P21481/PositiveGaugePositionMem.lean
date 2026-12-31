import P21481.HomogeneousBallOfSoftPosition
import P21481.SoftPositionTest
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped Pointwise

theorem positive_gauge_position_mem (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    {y : E} (hy : y ∈ D) (ht : 0 < gauge (K:Set E) y) :
    (gauge (K:Set E) y)⁻¹ • y ∈ (K:Set E) := by
  let t := gauge (K:Set E) y
  have hu : y ∈ t • (K:Set E) := by
    rw [he _ ht]
    exact subset_closure (show (y,t^(d+1)) ∈
      {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2} from ⟨hy,(hg _ hy).le⟩)
  obtain ⟨z,hz,heq⟩ := hu
  exact (show t⁻¹ • y = z by
    exact (congrArg (fun v => t⁻¹ • v) heq.symm).trans (inv_smul_smul₀ ht.ne' _)) ▸ hz

end P21481
