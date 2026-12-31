import P21481.IntrinsicViewLaw
import P21481.RankOnePoleImage
import P21481.AxisStretch
import P21481.ScaleMeasure
open MeasureTheory Measure Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem ProjectedViewLaw.principal [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Q : E →L[ℝ] E} {m : ℝ} {ρ : Measure E} (h : ProjectedViewLaw μ Q m ρ)
    (hQ : ‖Q‖ = 1) (hs : LinearMap.adjoint Q.toLinearMap = Q.toLinearMap)
    (ν : Measure (LinearMap.range Q.toLinearMap)) [ν.IsAddHaarMeasure] :
    let W := LinearMap.range Q.toLinearMap
    (Module.finrank ℝ W = 1 ∧ ∃ e : E, e ∈ W ∧ ‖e‖ = 1 ∧
      ρ = ENNReal.ofReal m • twoPoleLaw (Q e)) ∨
    (2 ≤ Module.finrank ℝ W ∧ ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ∞ ∧
      ρ = c • (singularRadialMeasure ν).map (fun w : W => Q w)) := by
  by_cases hk : 2 ≤ Module.finrank ℝ (LinearMap.range Q.toLinearMap)
  · obtain ⟨T,c,hc,ht,hT,hρ⟩ := h.intrinsic hk ν
    refine Or.inr ⟨hk,c,hc,ht,?_⟩
    simpa only [hT hs] using hρ
  rcases h with ⟨hk₁,e,he,hq,hρ⟩ | ⟨hk',_⟩
  · refine Or.inl ⟨hk₁,e,?_,he,?_⟩
    · rcases rank_one_pole_image Q hQ hs he hq with hp|hp
      · exact ⟨e,hp⟩
      exact ⟨-e,show Q (-e) = e by rw [map_neg,hp,neg_neg]⟩
    rw [rank_one_pole_law_image Q hQ hs he hq]
    exact hρ
  exact (hk hk').elim

end P21481
