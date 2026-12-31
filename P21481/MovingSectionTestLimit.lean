import P21481.MovingSectionAE
import P21481.CompactTestBound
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

theorem moving_section_test_limit (ht : Tendsto K atTop (𝓝 L)) (hc : ∀ i, Convex ℝ (K i : Set E))
    {S : Set E} (hs : IsCompact S) (hb : ∀ i, (K i : Set E) ⊆ S)
    (hf : ∀ i, Measurable (F i)) (hg : Measurable G)
    (hl : ∀ᵐ y ∂μ, y ∈ interior (L : Set E) → Tendsto (fun i => F i y) atTop (𝓝 (G y))) :
    CompactTestLimit (fun i => (μ.restrict (K i : Set E)).map (F i))
      ((μ.restrict (L : Set E)).map G) := by
  intro g hgc hcs _
  obtain ⟨M,hM,hm⟩ := compact_test_bound hgc hcs
  have hgm : Measurable (fun x => ENNReal.ofReal (g x)) := by fun_prop
  simp_rw [lintegral_map hgm (hf _),lintegral_map hgm hg,
    ← lintegral_indicator (K _).isCompact.measurableSet,
    ← lintegral_indicator L.isCompact.measurableSet]
  refine tendsto_lintegral_of_dominated_convergence (S.indicator (fun _ => M))
    (fun i => (hgm.comp (hf i)).indicator (K i).isCompact.measurableSet) ?_ ?_
    (moving_section_ae μ ht hc hl hgc)
  · intro i
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ (K i : Set E)
    · rw [indicator_of_mem hx,indicator_of_mem (hb i hx)]
      exact hm _
    rw [indicator_of_notMem hx]
    exact bot_le
  rw [lintegral_indicator hs.measurableSet,setLIntegral_const]
  exact ENNReal.mul_ne_top hM hs.measure_lt_top.ne

end P21481
