import P21481.GaugeFiniteConjugate
import P21481.ProjectedWeightLogConcave
import P21481.LogWeightSectionFinite
import P21481.HomogeneousBallOfWeightedVariance
import P21481.HomogeneousBallOfSoftPosition
import P21481.SoftPositionTest
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped Pointwise
variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- In the homothetic case, the two alternatives for the projected
fiber density suffice. The open-domain variance bound is still required. -/
theorem projected_ball_of_weighted_variance (μ : Measure E) [μ.IsAddHaarMeasure]
    (alex : AlexandrovExpansion μ) (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    {w : E → ℝ≥0∞} {c : ℝ≥0∞}
    (ho : IsOpen D) (hc : ConvexOn ℝ D G) (hw : ∀ z ∉ D, w z = 0)
    (hm : (μ.withDensity w).map (gradient G) = c • singularRadialMeasure μ)
    (hd : D = interior {z | ∃ t : ℝ, 0 < t ∧ z ∈ t • (K:Set E)})
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    (hp : 0 < c) (hfin : c ≠ ∞)
    (bl : WeightedVarianceBound μ) (hwmeas : Measurable w)
    (hwpos : ∀ x ∈ D, 0 < w x ∧ w x ≠ ∞)
    (hroot : Module.finrank ℝ E < d →
      ConcaveOn ℝ D (fun x => (w x).toReal ^ ((d-Module.finrank ℝ E:ℕ):ℝ)⁻¹))
    (hconst : Module.finrank ℝ E = d → ∃ r, ∀ x ∈ D, w x = r)
    (hne : D.Nonempty)
    (hK : Convex ℝ (K:Set E)) (hn : 1 < d) (hk : Module.finrank ℝ E ≤ d) :
    Module.finrank ℝ E = d ∧ ∃ r : ℝ, 0 < r ∧ (K:Set E) = closedBall 0 r := by
  have hl := projected_weight_log_concave hk hc.1 hwpos hroot hconst
  exact homogeneous_ball_of_weighted_variance μ alex K ho hc hw hm hd hg he hp hfin
    (log_weight_section_finite μ ho hne hwpos hl K) bl hwmeas hwpos hl
    (gauge_finite_conjugate K (by omega) hg he) hne hK hn hk

end P21481
