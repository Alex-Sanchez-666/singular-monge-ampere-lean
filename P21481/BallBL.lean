import P21481.ScalarBLProof
import P21481.ProjectionExpansion
import P21481.ExpansionProof
import P21481.BallLemma
import P21481.PlateauLemma
import P21481.PropagationInHeight

section
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem ball_lemma_variance (μ : Measure E) [μ.IsAddHaarMeasure]
    (K : NonemptyCompacts E) (hc : Convex ℝ (K : Set E)) (h0 : 0 ∈ (K : Set E))
    (hi : (interior (K : Set E)).Nonempty)
    {d : ℕ} (hn : 1 < d) (hk : Module.finrank ℝ E ≤ d)
    {w : E → ℝ≥0∞} {c : ℝ≥0∞} (hp : 0 < c) (hfin : c ≠ ∞)
    (hw : ∀ z ∉ interior (gaugeDomain (K : Set E)), w z = 0)
    (hpos : ∀ x ∈ interior (gaugeDomain (K : Set E)), 0 < w x ∧ w x ≠ ∞)
    (hl : ConcaveOn ℝ (interior (gaugeDomain (K : Set E))) (fun x => Real.log (w x).toReal))
    (hm : (μ.withDensity w).map (gradient (fun z => gauge (K : Set E) z ^ (d+1))) =
      c • singularRadialMeasure μ) :
    Module.finrank ℝ E = d ∧ ∃ r : ℝ, 0 < r ∧ (K : Set E) = closedBall 0 r := by
  exact ball_lemma μ (alexandrov_expansion_proved μ) (scalar_brascamp_lieb_proved μ) K hc h0 hi hn hk hp hfin hw hpos hl hm

end P21481
end
