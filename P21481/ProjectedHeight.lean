import P21481.ConvexDescend
import P21481.LimitHeightFiber
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem projected_height (u : ℕ → E → ℝ)
    (hn : ∀ i z, 0 ≤ u i z) (h0 : ∀ i, u i 0 = 0)
    {C : ℝ} (hb : ∀ i, sectionAt univ (u i) 1 ⊆ closedBall (0:E) C)
    (A : ℕ → ℝ → NonemptyCompacts E) (B : ℝ → NonemptyCompacts E)
    (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t)))
    {W : Submodule ℝ E} {ρ α : Measure E} (h : AngularRepresentation W ρ α)
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (ht : ∀ v > 0, Tendsto B (𝓝[>] v) (𝓝 (B v)))
    (hc : ∀ i, ConvexOn ℝ univ (u i))
    (σ : ℕ → Measure E) (hs : CompactTestLimit σ ρ)
    (hσ : ∀ i S, MeasurableSet S → σ i S = μ (slopeImage univ (u i) S))
    (T : W ≃ₗ[ℝ] W) :
    ∃ G : W → ℝ, ConvexOn ℝ ((T ∘ W.orthogonalProjectionOnto) '' heightDomain B) G ∧
      ∀ y ∈ heightDomain B, limitHeight B y = G (T (W.orthogonalProjectionOnto y)) := by
  apply convex_descend (T.toLinearMap.comp W.orthogonalProjectionOnto.toLinearMap)
    (limit_height_convex hc h0 ha hA)
  intro x hx y hy he
  exact limit_height_fiber u hn h0 hb A B ha hA h μ ht hc σ hs hσ hx hy (T.injective he)

end P21481
