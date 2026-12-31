import P21481.GaugeCutoffMem
import P21481.JointRadialLaw
import P21481.SupportPositiveSphereAE
import P21481.GaugeRaySplit
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]



theorem soft_position_mem (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    {η : ℝ} (hη : 0 < η) {y : E} (hy : y ∈ D) :
    (gauge (K:Set E) y + η)⁻¹ • y ∈ (K:Set E) := by
  have hp : 0 ≤ gauge (K:Set E) y := gauge_nonneg _
  have ht : 0 < gauge (K:Set E) y + η := by positivity
  have hu : y ∈ (gauge (K:Set E) y + η) • (K:Set E) := by
    rw [he _ ht]
    exact subset_closure (show (y,(gauge (K:Set E) y + η)^(d+1)) ∈
      {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2} from
        ⟨hy,(hg _ hy).le.trans (pow_le_pow_left₀ hp (by linarith) _)⟩)
  obtain ⟨z,hz,heq⟩ := hu
  exact (show (gauge (K:Set E) y + η)⁻¹ • y = z by
    exact (congrArg (fun v => (gauge (K:Set E) y + η)⁻¹ • v) heq.symm).trans
      (inv_smul_smul₀ ht.ne' _)) ▸ hz

end P21481
