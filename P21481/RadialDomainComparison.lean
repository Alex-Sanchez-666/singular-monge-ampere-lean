import P21481.StrictGapRegion
import P21481.RadialNoExpandedSlopes
import P21481.ShearComparison
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem radial_domain_comparison (μ : Measure E) [μ.IsAddHaarMeasure]
    {D F O : Set E} {V W : E → ℝ}
    (ho : IsOpen O) (hb : Bornology.IsBounded O) (hd : O ⊆ D) (hs : O ⊆ F)
    (hc : ConvexOn ℝ D V) (hv : ContinuousOn V (closure O))
    (hw : ContinuousOn W (closure O)) (hf : ∀ y ∈ frontier O, W y ≤ V y)
    (hm : ∀ A ⊆ D, MeasurableSet A → μ (slopeImage D V A) = singularRadialMeasure μ A)
    (hn : ∀ A ⊆ F, MeasurableSet A → μ (slopeImage F W A) = singularRadialMeasure μ A) :
    ∀ x ∈ O, W x ≤ V x := by
  intro x hx
  by_contra! hh
  obtain ⟨c,b,G,hc',hg,hne,hi,hl,hr⟩ := strict_gap_region ho hb hv hw hf hx hh
  have hsub : G ⊆ O := subset_closure.trans hi
  have hbg := hb.subset hsub
  have h := comparison_slope_image (W:=fun y => c * W y + b) hg hbg.isCompact_closure
    (hi.trans hd) (hi.trans hs) hc (hv.mono (hi.trans subset_closure)) hl hr
  exact radial_no_expanded_slopes μ hg hne hbg (hm _ (hsub.trans hd) hg.measurableSet)
    (hn _ (hsub.trans hs) hg.measurableSet) hc' h

end P21481
