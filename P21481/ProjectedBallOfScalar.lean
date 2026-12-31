import P21481.WeightedVarianceOfScalar
import P21481.ProjectedBallOfWeightedVariance
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped Pointwise
variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- Homothetic projected sections with the stated gauge and epigraph data.
The only external inputs here are Alexandrov and scalar Brascamp–Lieb. -/
theorem projected_ball_of_scalar (μ : Measure E) [μ.IsAddHaarMeasure]
    (alex : AlexandrovExpansion μ) (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    {w : E → ℝ≥0∞} {c : ℝ≥0∞}
    (ho : IsOpen D) (hc : ConvexOn ℝ D G) (hw : ∀ z ∉ D, w z = 0)
    (hm : (μ.withDensity w).map (gradient G) = c • singularRadialMeasure μ)
    (hd : D = interior {z | ∃ t : ℝ, 0 < t ∧ z ∈ t • (K:Set E)})
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    (hp : 0 < c) (hfin : c ≠ ∞)
    (bl : ScalarBrascampLieb μ) (hwmeas : Measurable w)
    (hwpos : ∀ x ∈ D, 0 < w x ∧ w x ≠ ∞)
    (hroot : Module.finrank ℝ E < d →
      ConcaveOn ℝ D (fun x => (w x).toReal ^ ((d-Module.finrank ℝ E:ℕ):ℝ)⁻¹))
    (hconst : Module.finrank ℝ E = d → ∃ r, ∀ x ∈ D, w x = r)
    (hne : D.Nonempty)
    (hK : Convex ℝ (K:Set E)) (hn : 1 < d) (hk : Module.finrank ℝ E ≤ d) :
    Module.finrank ℝ E = d ∧ ∃ r : ℝ, 0 < r ∧ (K:Set E) = closedBall 0 r := by
  exact projected_ball_of_weighted_variance μ alex K ho hc hw hm hd hg he hp hfin
    (weighted_variance_of_scalar μ bl) hwmeas hwpos hroot hconst hne hK hn hk

end P21481
