import P21481.StrictPolarSlopes
import P21481.SectionRankTail
import P21481.BodyGainRank
open TopologicalSpace MeasureTheory Metric Set
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem strict_polar_tail (μ : Measure E) [μ.IsAddHaarMeasure]
    {u : E → ℝ} (hc : ConvexOn ℝ univ u) (h0 : u 0 = 0) (hn : ∀ z, 0 ≤ u z)
    {v C : ℝ} (hv : 0 < v) (hs : sectionAt univ u 1 ⊆ closedBall (0:E) C)
    {K : NonemptyCompacts E} (hk : (K : Set E) = sectionAt univ u v)
    {σ : Measure E} (hσ : ∀ S, MeasurableSet S → σ S = μ (slopeImage univ u S)) (N : ℝ) :
    ENNReal.ofReal N * σ {x | bodyGain K x 0 < v ∧ N ≤ ‖x‖} ≤
      chordBound μ (max 1 v * C) v := by
  have hm : MeasurableSet {x | bodyGain K x 0 < v ∧ N ≤ ‖x‖} :=
    (measurableSet_lt (bodyGain_rank_continuous K 0).measurable measurable_const).inter
      (measurableSet_le measurable_const measurable_norm)
  rw [hσ _ hm]
  refine section_rank_tail μ hc h0 hv (section_height_bound (fun z _ => hn z) hs hv)
    hm ?_ (fun _ hx => hx.2)
  rintro y ⟨x,hx,hy⟩
  exact strict_polar_slopes hn hv hk hx.1 hy

end P21481
