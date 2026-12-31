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

theorem moving_section_ae (ht : Tendsto K atTop (𝓝 L)) (hc : ∀ i, Convex ℝ (K i : Set E))
    (hl : ∀ᵐ y ∂μ, y ∈ interior (L : Set E) → Tendsto (fun i => F i y) atTop (𝓝 (G y)))
    {g : E → ℝ} (hg : Continuous g) :
    ∀ᵐ y ∂μ, Tendsto (fun i => (K i : Set E).indicator (fun z => ENNReal.ofReal (g (F i z))) y)
      atTop (𝓝 ((L : Set E).indicator (fun z => ENNReal.ofReal (g (G z))) y)) := by
  have hf : ∀ᵐ y ∂μ, y ∉ frontier (L : Set E) := by
    rw [ae_iff]
    simpa using (body_limit_convex ht hc).addHaar_frontier μ
  filter_upwards [hl,hf] with y hy hn
  by_cases h : y ∈ (L : Set E)
  · have hi : y ∈ interior (L : Set E) := by
      by_contra he
      exact hn ⟨subset_closure h,he⟩
    obtain ⟨r,hr,he⟩ := eventual_body_inner_ball ht hc hi
    rw [indicator_of_mem h]
    apply (((ENNReal.continuous_ofReal.comp hg).tendsto _).comp (hy hi)).congr'
    filter_upwards [he] with i hi'
    exact (indicator_of_mem (hi' (mem_closedBall_self hr.le)) (fun z => ENNReal.ofReal (g (F i z)))).symm
  rw [indicator_of_notMem h]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventual_body_outside ht h] with i hi
  exact (indicator_of_notMem hi (fun z => ENNReal.ofReal (g (F i z)))).symm

end P21481
