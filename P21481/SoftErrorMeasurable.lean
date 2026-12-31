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

theorem soft_error_measurable (μ : Measure E) [μ.IsAddHaarMeasure]
    (K : NonemptyCompacts E) {D : Set E} {G : E → ℝ} {d : ℕ}
    {w : E → ℝ≥0∞} {c : ℝ≥0∞}
    (ho : IsOpen D) (hc : ConvexOn ℝ D G) (hw : ∀ z ∉ D, w z = 0)
    (hm : (μ.withDensity w).map (gradient G) = c • singularRadialMeasure μ)
    (hd : D = interior {z | ∃ t : ℝ, 0 < t ∧ z ∈ t • (K:Set E)})
    (hg : ∀ z ∈ D, G z = gauge (K:Set E) z ^ (d+1))
    (he : ∀ t : ℝ, 0 < t → t • (K:Set E) =
      {z | (z,t^(d+1)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    (b η : ℝ) :
    let g := gauge (K:Set E)
    AEMeasurable (fun y => ENNReal.ofReal
      (Real.exp (-(g y^b)) * softRadialError b η (g y))) (μ.withDensity w) := by
  classical
  intro g
  let r := D.piecewise g (fun _ => 0)
  have hg' : ConvexOn ℝ D g := by
    simpa [g] using gauge_power_convex K ho hc hd hg he (b := 1) le_rfl
  have hr : Measurable r :=
    (hg'.continuousOn ho).measurable_piecewise continuousOn_const ho.measurableSet
  have hu : Measurable (fun y => ENNReal.ofReal
      (Real.exp (-(r y^b)) * softRadialError b η (r y))) := by
    unfold softRadialError
    fun_prop
  apply hu.aemeasurable.congr
  filter_upwards [transport_pair_regular μ ho hc hw hm (support_convex_univ K)] with y hy
  simp [r,hy.1]

end P21481
