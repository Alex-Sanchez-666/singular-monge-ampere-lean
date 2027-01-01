import P21481.CylinderLimitOfProfiles
import P21481.ErrorAscoli
open MeasureTheory Set Metric Filter Topology TopologicalSpace
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem cylinder_pointwise_bound (V : Submodule ℝ E) (k : ℕ)
    {f : E → ℝ} (hc : ConvexOn ℝ univ f) (hn : ∀ x, 0 ≤ f x)
    (hj : IsCompact (closure (Vᗮ.orthogonalProjectionOnto '' dualEffective f)))
    {t : ℕ → ℝ} (ht : ∀ i, 0 < t i)
    (hl : ∀ x ∈ V, BddAbove (range fun i => f ((t i)^((k:ℝ)/(k+1)) • x) / t i))
    (y : E) : BddAbove (range fun i => cylinderPotential V f k (t i) y) := by
  let x := V.starProjection y
  let z := Vᗮ.orthogonalProjectionOnto y
  obtain ⟨M,hM⟩ := hl x (V.starProjection_apply_mem y)
  refine ⟨M + baseSupport (closure (Vᗮ.orthogonalProjectionOnto '' dualEffective f)) z,?_⟩
  rintro _ ⟨i,rfl⟩
  exact (support_increment Vᗮ hc hn hj ((t i)^((k:ℝ)/(k+1)) • x) z (ht i)).trans
    (add_le_add (hM ⟨i,rfl⟩) le_rfl)

end P21481
