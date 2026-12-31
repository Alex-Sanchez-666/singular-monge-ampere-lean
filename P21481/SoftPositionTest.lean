import P21481.SoftPositionMem
import P21481.SoftPositionLocallyLipschitz
import P21481.PowerSlopeFromHeight
import P21481.JointRadialLaw
import P21481.SupportPositiveSphereAE
import P21481.GaugeRaySplit
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]


theorem soft_position_test (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    (ho : IsOpen D) (hc : ConvexOn ℝ D G)
    (hd : D = interior {z | ∃ t : ℝ, 0 < t ∧ z ∈ t • (K:Set E)})
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    : ∃ R : ℝ, 0 ≤ R ∧ ∀ η : ℝ, 0 < η →
      let Z := fun y => (gauge (K:Set E) y + η)⁻¹ • y
      (∀ y ∈ D, ‖Z y‖ ≤ R) ∧ LocallyLipschitzOn D Z := by
  obtain ⟨R,hR⟩ := K.isCompact.exists_bound_of_continuousOn
    (show ContinuousOn (fun y => y) (K:Set E) from continuousOn_id)
  have hg' : ConvexOn ℝ D (gauge (K:Set E)) := by
    simpa using gauge_power_convex K ho hc hd hg he (b := 1) le_rfl
  refine ⟨max R 0,le_max_right _ _,?_⟩
  intro η hη Z
  have hb (y : E) (hy : y ∈ D) : ‖Z y‖ ≤ max R 0 :=
    (hR _ (soft_position_mem K hg he hη hy)).trans (le_max_left _ _)
  exact ⟨hb,soft_position_locally_lipschitz (hg'.locallyLipschitzOn ho)
    (fun _ _ => gauge_nonneg _) hη (le_max_right _ _) hb⟩

end P21481
