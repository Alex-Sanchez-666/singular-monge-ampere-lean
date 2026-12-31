import P21481.HomogeneousPair
import P21481.GaugePosOnRay
import P21481.DyadicGauge
open TopologicalSpace Metric Set Filter Topology
open scoped Pointwise RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

open MeasureTheory
open scoped ENNReal
variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem transport_pair_regular (μ : Measure E) [μ.IsAddHaarMeasure]
    {D : Set E} {G : E → ℝ} {w : E → ℝ≥0∞} {c : ℝ≥0∞}
    (ho : IsOpen D) (hc : ConvexOn ℝ D G) (hw : ∀ z ∉ D, w z = 0)
    (hm : (μ.withDensity w).map (gradient G) = c • singularRadialMeasure μ)
    {H : E → ℝ} (hh : ConvexOn ℝ univ H) :
    ∀ᵐ y ∂μ.withDensity w, y ∈ D ∧ y ≠ 0 ∧ DifferentiableAt ℝ G y ∧
      gradient G y ≠ 0 ∧ DifferentiableAt ℝ H (gradient G y) := by
  have hd : ∀ᵐ y ∂μ.withDensity w, y ∈ D := by
    have he : D.indicator w = w := by
      funext y
      by_cases h : y ∈ D
      · exact indicator_of_mem h _
      · rw [indicator_of_notMem h, hw y h]
    rw [← he,withDensity_indicator ho.measurableSet]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem ho.measurableSet)
  have hn : ∀ᵐ y ∂μ, y ≠ 0 := by
    rw [ae_iff]
    simp
  have ha : (μ.withDensity w).map (gradient G) ≪ μ := by
    rw [hm]
    exact (show c • singularRadialMeasure μ ≪ singularRadialMeasure μ from
      fun s hs => by rw [Measure.smul_apply,hs,smul_zero]).trans
        (withDensity_absolutelyContinuous _ _)
  have hb := withDensity_absolutelyContinuous μ w
  filter_upwards [hd,hb.ae_le hn,hb.ae_le (ae_diff_convex_interior μ hc),
    ae_of_ae_map (gradient_measurable G).aemeasurable
      (ha.ae_le (hn.and (ae_diff_convex_interior μ hh)))] with y hy hny hdy hx
  exact ⟨hy,hny,hdy (show y ∈ interior D by rwa [ho.interior_eq]),hx.1,hx.2 (by simp)⟩

end P21481
