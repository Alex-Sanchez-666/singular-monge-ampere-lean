import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Analysis.Calculus.Rademacher
import P21481.GradientSlope
import P21481.Restriction
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : E → ℝ} {v : ℝ}

theorem ae_diff_convex_interior [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {D : Set E} (hc : ConvexOn ℝ D u) :
    ∀ᵐ y ∂μ, y ∈ interior D → DifferentiableAt ℝ u y := by
  have hl (x : E) (hx : x ∈ interior D) :
      ∃ U ∈ 𝓝 x, ∀ᵐ y ∂μ, y ∈ U → DifferentiableAt ℝ u y := by
    obtain ⟨K,T,hT,ht⟩ := hc.locallyLipschitzOn_interior hx
    rw [isOpen_interior.nhdsWithin_eq hx] at hT
    refine ⟨interior T,interior_mem_nhds.mpr hT,?_⟩
    filter_upwards [ht.ae_differentiableWithinAt_of_mem (μ := μ)] with y hy hm
    exact (hy (interior_subset hm)).differentiableAt (mem_interior_iff_mem_nhds.mp hm)
  choose U hu he using hl
  obtain ⟨t,ht,hs⟩ := (HereditarilyLindelofSpace.isLindelof (interior D)).elim_nhds_subcover' U hu
  have hh : ∀ᵐ y ∂μ, ∀ x ∈ t, y ∈ U x x.property → DifferentiableAt ℝ u y :=
    (ae_ball_iff ht).mpr fun x _ => he x x.property
  filter_upwards [hh] with y hy hm
  obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp (hs hm)
  exact hy x hx h

end P21481
