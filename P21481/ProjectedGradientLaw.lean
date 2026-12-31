import P21481.ProjectedRankOne
import P21481.ProjectedHighRank
import P21481.RankOneRadial
import P21481.LimitGradientLaw
import P21481.ProjectedWeightShape
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open scoped InnerProductSpace

theorem projected_gradient_law [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Q : E →L[ℝ] E} {m : ℝ} {ρ : Measure E} (h : ProjectedViewLaw μ Q m ρ)
    (hQ : LinearMap.adjoint Q.toLinearMap = Q.toLinearMap) (hn : ‖Q‖ = 1) (hm : 0 < m)
    (ν : Measure (LinearMap.range Q.toLinearMap)) [ν.IsAddHaarMeasure]
    (T : LinearMap.range Q.toLinearMap ≃ₗ[ℝ] LinearMap.range Q.toLinearMap)
    {a : ℝ} (ha : 0 < a) (ht : ∀ z : LinearMap.range Q.toLinearMap, (T z:E) = a • Q z)
    {D : Set E} (ho : IsOpen D) {f : E → ℝ} {G : LinearMap.range Q.toLinearMap → ℝ}
    (hf : ConvexOn ℝ D f)
    (hl : (μ.restrict D).map (gradient f) = ρ)
    {w : LinearMap.range Q.toLinearMap → ℝ≥0∞} :
    let W := LinearMap.range Q.toLinearMap
    (∀ x ∈ D, f x = G (T (W.orthogonalProjectionOnto x))) →
    ConvexOn ℝ ((T ∘ W.orthogonalProjectionOnto) '' D) G →
    (μ.restrict D).map (T ∘ W.orthogonalProjectionOnto) = ν.withDensity w →
    ∃ d : ℝ≥0∞, 0 < d ∧ d ≠ ∞ ∧ (ν.withDensity w).map (gradient G) =
      d • singularRadialMeasure ν := by
  intro W hg hc hw
  have he := (weighted_gradient_map μ W T ν ho hf hg hc hw).trans hl
  by_cases hk : 2 ≤ Module.finrank ℝ W
  · exact projected_high_rank h hQ hk ν T ha ht _ he
  rcases h with ⟨h1,e,he',hq,hr⟩ | ⟨hk',_⟩
  · rw [hr] at he
    obtain ⟨b,hb,hb',hb''⟩ := projected_rank_one Q hn hQ h1 he' hq ν T ht _ hm he
    obtain ⟨c,hc',hc'',hc'''⟩ := rank_one_radial ν h1
    refine ⟨b*c,ENNReal.mul_pos hb.ne' hc'.ne',ENNReal.mul_ne_top hb' hc'',?_⟩
    exact hb''.trans ((congrArg (fun ξ : Measure W => b • ξ) hc''').trans (smul_smul _ _ _))
  exact (hk hk').elim

end P21481
