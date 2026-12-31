import P21481.GaugeEpigraph
import P21481.GaugePowerInterior
import P21481.WeightedVarianceOfScalar
import P21481.LogWeightSectionFinite
import P21481.GaugeFiniteConjugate
import P21481.HomogeneousBallOfWeightedVariance
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- The ball lemma for any convex body containing the origin, possibly
on its boundary. The weight is extended by zero off the open cone. -/
theorem ball_lemma (μ : Measure E) [μ.IsAddHaarMeasure]
    (alex : AlexandrovExpansion μ) (bl : ScalarBrascampLieb μ)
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
  have he := gauge_epigraph hc h0 K.isCompact hi d
  have hne := hi.mono (interior_mono (gauge_domain_subset (K : Set E)))
  exact homogeneous_ball_of_weighted_variance μ alex K isOpen_interior
    (gauge_power_on_interior hc h0 (d+1)) hw hm rfl (fun _ _ => rfl) he hp hfin
    (log_weight_section_finite μ isOpen_interior hne hpos hl K)
    (weighted_variance_of_scalar μ bl)
    (log_concave_weight_measurable isOpen_interior hw hpos hl) hpos hl
    (gauge_finite_conjugate K (Nat.zero_lt_of_lt hn) (fun _ _ => rfl) he) hne hc hn hk

end P21481
