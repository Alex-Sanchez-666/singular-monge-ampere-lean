import P21481.MovingPolarLimit
import P21481.IntegratedVolumeLimit
import P21481.StrictPolarBound
import P21481.CompactTestLimit
import P21481.BodyGainLimit
import P21481.BodyGainRank
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem section_polar_limit (μ : Measure E) [μ.IsAddHaarMeasure]
    {u : ℕ → E → ℝ} (hn : ∀ i z, 0 ≤ u i z) (h0 : ∀ i, u i 0 = 0)
    (hc : ∀ i, ConvexOn ℝ univ (u i))
    {C : ℝ} (hb : ∀ i, sectionAt univ (u i) 1 ⊆ closedBall (0:E) C)
    {A : ℕ → NonemptyCompacts E} {K : NonemptyCompacts E}
    {v : ℝ} (hv : 0 < v) (ha : ∀ i, (A i : Set E) = sectionAt univ (u i) v)
    (ht : Tendsto A atTop (𝓝 K))
    {σ : ℕ → Measure E} {ρ α : Measure E} {W : Submodule ℝ E}
    (hs : CompactTestLimit σ ρ) (h : AngularRepresentation W ρ α)
    (hσ : ∀ i S, MeasurableSet S → σ i S = μ (slopeImage univ (u i) S)) :
    Tendsto (fun i => σ i {x | bodyGain (A i) x 0 < v}) atTop
      (𝓝 (∫⁻ θ, ENNReal.ofReal v / ENNReal.ofReal (bodyGain K θ 0) ∂α)) ∧
    (∫⁻ θ, ENNReal.ofReal v / ENNReal.ofReal (bodyGain K θ 0) ∂α) ≤ μ (K : Set E) := by
  have hp := moving_polar_limit hs h ht hv (chordBound_lt_top μ (max 1 v * C) v)
    (fun i n => by
      simpa only [ENNReal.ofReal_natCast] using
        strict_polar_tail μ (hc i) (h0 i) (hn i) hv (hb i) (ha i) (hσ i) n)
  refine ⟨hp,le_of_tendsto_of_tendsto hp (section_volume_limit μ hn hb hv ha ht) ?_⟩
  refine Eventually.of_forall fun i => ?_
  simpa only [ha i] using strict_polar_bound μ (hn i) hv (ha i) (hσ i)

end P21481
