import P21481.VarianceLemma
import P21481.AeDiffConvexInterior
open Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable [MeasurableSpace E] [BorelSpace E]
theorem ae_diff_test (μ : Measure E) [μ.IsAddHaarMeasure] {D : Set E} (ho : IsOpen D)
    {Z : E → F} (hz : LocallyLipschitzOn D Z) :
    ∀ᵐ y ∂μ, y ∈ D → DifferentiableAt ℝ Z y := by
  have hl (x : E) (hx : x ∈ D) :
      ∃ U ∈ 𝓝 x, ∀ᵐ y ∂μ, y ∈ U → DifferentiableAt ℝ Z y := by
    obtain ⟨K,T,hT,ht⟩ := hz hx
    rw [ho.nhdsWithin_eq hx] at hT
    refine ⟨interior T,interior_mem_nhds.mpr hT,?_⟩
    filter_upwards [ht.ae_differentiableWithinAt_of_mem (μ := μ)] with y hy hm
    exact (hy (interior_subset hm)).differentiableAt (mem_interior_iff_mem_nhds.mp hm)
  choose U hu he using hl
  obtain ⟨t,ht,hs⟩ := (HereditarilyLindelofSpace.isLindelof D).elim_nhds_subcover' U hu
  have hh : ∀ᵐ y ∂μ, ∀ x ∈ t, y ∈ U x x.property → DifferentiableAt ℝ Z y :=
    (ae_ball_iff ht).mpr fun x _ => he x x.property
  filter_upwards [hh] with y hy hm
  obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp (hs hm)
  exact hy x hx h

end P21481
