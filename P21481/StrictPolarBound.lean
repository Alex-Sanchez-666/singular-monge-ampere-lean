import P21481.StrictPolarTail
import P21481.CompactTestLimit
import P21481.BodyGainLimit
import P21481.BodyGainRank
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem strict_polar_bound (μ : Measure E)
    {u : E → ℝ} (hn : ∀ z, 0 ≤ u z) {v : ℝ} (hv : 0 < v)
    {K : NonemptyCompacts E} (hk : (K : Set E) = sectionAt univ u v)
    {σ : Measure E} (hσ : ∀ S, MeasurableSet S → σ S = μ (slopeImage univ u S)) :
    σ {x | bodyGain K x 0 < v} ≤ μ (K : Set E) := by
  rw [hσ _ (measurableSet_lt (bodyGain_rank_continuous K 0).measurable measurable_const)]
  apply measure_mono
  rintro y ⟨x,hx,hy⟩
  rw [hk]
  exact strict_polar_slopes hn hv hk hx hy

end P21481
