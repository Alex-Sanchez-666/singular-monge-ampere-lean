import P21481.CompactVarianceBound
import P21481.EventuallyInnerCore
import P21481.VarianceExhaustion
import P21481.VarianceLossMeasurable
import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem weighted_variance_of_compact (μ : Measure E)
    (hcompact : CompactVarianceBound μ) : WeightedVarianceBound μ := by
  intro D w V Z B ho hv hw hz hwpos hlog _ hbound hlip he
  obtain ⟨R,hR⟩ := hbound
  have hs : ∀ᵐ y ∂μ.withDensity w, y ∈ D := by
    have hi : D.indicator w = w := by
      funext x
      by_cases hx : x ∈ D
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx,hz x hx]
    rw [← hi,withDensity_indicator ho.measurableSet]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem ho.measurableSet)
  rcases D.eq_empty_or_nonempty with hd | ⟨x,hx⟩
  · subst D
    have h0 : w = 0 := funext fun x => hz x (by simp)
    exact ⟨0,by simp [h0]⟩
  have hr : 0 ≤ R := (norm_nonneg _).trans (hR x hx)
  refine variance_exhaustion (μ.withDensity w) (Z := Z) (W := fun y => Real.exp (-(V y)))
    hr (fun _ => (Real.exp_pos _).le) (hs.mono fun y hy => hR y hy)
    (variance_loss_measurable _ ho hs (hv.continuousOn ho) hlip.continuousOn)
    (s := innerCore D) (fun n => (innerCore_compact D n).measurableSet) ?_ ?_
  · filter_upwards [hs] with y hy
    exact (eventually_innerCore ho hy).mono fun _ hn => interior_subset hn
  · filter_upwards [eventually_innerCore ho hx] with n hn
    obtain ⟨a,ha⟩ := hcompact D (innerCore D n) w V Z B (innerCore_compact D n)
      (innerCore_convex hv.1 n) ⟨x,hn⟩ (innerCore_subset D n) ho hv hw hwpos hlog hlip
      (ae_restrict_of_ae he)
    exact ⟨a,ha.trans (lintegral_mono' Measure.restrict_le_self le_rfl)⟩

end P21481
