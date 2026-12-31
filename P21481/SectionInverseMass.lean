import P21481.EntireDualRank
import P21481.SectionInteriorRank
import P21481.AeDiffConvexInterior
import Mathlib.Analysis.Convex.Measure
import P21481.GradientSlope
import P21481.Restriction
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : E → ℝ} {v : ℝ}
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem section_inverse_mass (μ : Measure E) [μ.IsAddHaarMeasure]
    (hc : ConvexOn ℝ univ u) (h0 : u 0 = 0) (v : ℝ)
    (S : Set E) (hS : MeasurableSet S) :
    (μ.restrict (sectionAt univ u v)).map (gradient (entireDual u)) S =
      μ (slopeImage univ u S ∩ sectionAt univ u v) := by
  rw [Measure.map_apply (gradient_measurable _) hS,
    Measure.restrict_apply ((gradient_measurable _) hS)]
  have hf : ∀ᵐ y ∂μ, y ∉ frontier (sectionAt univ u v) := by
    rw [ae_iff]
    simpa using (sectionAt_convex univ u v).addHaar_frontier μ
  apply measure_congr
  filter_upwards [hf,ae_diff_convex_interior μ (entireDual_convex u v)] with y hn hd
  have hi (h : y ∈ sectionAt univ u v) : y ∈ interior (sectionAt univ u v) := by
    by_contra he
    exact hn ⟨subset_closure h,he⟩
  apply propext
  constructor
  · rintro ⟨hy,h⟩
    obtain ⟨x,hx⟩ := section_interior_has_rank hc h0 (hi h)
    change gradient (entireDual u) y ∈ S at hy
    rw [entireDual_rank (hi h) (hd (hi h)) hx] at hy
    exact ⟨⟨x,hy,hx⟩,h⟩
  rintro ⟨⟨x,hx,hy⟩,h⟩
  refine ⟨?_,h⟩
  change gradient (entireDual u) y ∈ S
  rwa [entireDual_rank (hi h) (hd (hi h)) hy]

end P21481
