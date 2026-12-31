import P21481.MovingSectionAE
import P21481.EventualBodyMembership
import P21481.CompactTestLimit
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
open MeasureTheory Set Metric Filter Topology TopologicalSpace
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {K : ℕ → NonemptyCompacts E} {L : NonemptyCompacts E}
  {F : ℕ → E → E} {G : E → E}

theorem moving_section_moment_le (ht : Tendsto K atTop (𝓝 L))
    (hc : ∀ i, Convex ℝ (K i : Set E)) (hf : ∀ i, Measurable (F i))
    (hl : ∀ᵐ y ∂μ, y ∈ interior (L : Set E) → Tendsto (fun i => F i y) atTop (𝓝 (G y)))
    {C : ℝ≥0∞} (hb : ∀ i, (∫⁻ y in (K i : Set E), ENNReal.ofReal ‖F i y‖ ∂μ) ≤ C) :
    (∫⁻ y in (L : Set E), ENNReal.ofReal ‖G y‖ ∂μ) ≤ C := by
  let f := fun i => (K i : Set E).indicator (fun y => ENNReal.ofReal ‖F i y‖)
  have hm (i : ℕ) : Measurable (f i) :=
    (hf i).norm.ennreal_ofReal.indicator (K i).isCompact.measurableSet
  rw [← lintegral_indicator L.isCompact.measurableSet]
  have he := moving_section_ae μ ht hc hl continuous_norm
  refine le_trans ?_ ((lintegral_liminf_le (μ := μ) hm).trans
    (show liminf (fun i => ∫⁻ y, f i y ∂μ) atTop ≤ C from ?_))
  · exact le_of_eq (lintegral_congr_ae (he.mono fun _ h => h.liminf_eq.symm))
  suffices liminf (fun i => ∫⁻ y, f i y ∂μ) atTop ≤ liminf (fun _ : ℕ => C) atTop by simpa using this
  refine liminf_le_liminf ?_
  apply Eventually.of_forall
  intro i
  unfold f
  rw [lintegral_indicator (K i).isCompact.measurableSet]
  exact hb i

end P21481
