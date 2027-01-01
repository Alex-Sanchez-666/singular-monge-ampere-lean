import P21481.ConvexFamilySubsequence
import P21481.CylinderPointwiseBound
import P21481.CylinderLimitOfProfiles
import P21481.ErrorAscoli
open MeasureTheory Set Metric Filter Topology TopologicalSpace
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem cylinder_subsequence (V : Submodule ℝ E) (k : ℕ)
    {f : E → ℝ} (hc : ConvexOn ℝ univ f) (hn : ∀ x, 0 ≤ f x)
    (hj : IsCompact (closure (Vᗮ.orthogonalProjectionOnto '' dualEffective f)))
    {t : ℕ → ℝ} (ht : ∀ i, 0 < t i)
    (hl : ∀ x ∈ V, BddAbove (range fun i => f ((t i)^((k:ℝ)/(k+1)) • x) / t i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ H : E → ℝ,
      TendstoLocallyUniformly (fun i => cylinderPotential V f k (t (φ i))) H atTop := by
  exact convex_family_subsequence (fun i => cylinderPotential V f k (t i))
    (fun i => cylinderPotential_convex V k hc (ht i))
    (fun i _ => div_nonneg (hn _) (ht i).le)
    (cylinder_pointwise_bound V k hc hn hj ht hl)

theorem cylinder_long_trace (V : Submodule ℝ E) (k : ℕ)
    {f : E → ℝ} {t : ℕ → ℝ} {H : E → ℝ}
    (h : TendstoLocallyUniformly (fun i => cylinderPotential V f k (t i)) H atTop)
    {x : E} (hx : x ∈ V) :
    Tendsto (fun i => f ((t i)^((k:ℝ)/(k+1)) • x) / t i) atTop (𝓝 (H x)) := by
  simpa [cylinderScale] using cylinder_pointwise V f k h ⟨x,hx⟩ 0

end P21481
