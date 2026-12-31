import P21481.MovingSectionAE
import P21481.CompactTestLimit
import P21481.BodyGainLimit
import P21481.BodyGainRank
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem moving_body_mass (μ : Measure E) [μ.IsAddHaarMeasure]
    {A : ℕ → NonemptyCompacts E} {K : NonemptyCompacts E}
    (ha : Tendsto A atTop (𝓝 K)) (hc : ∀ i, Convex ℝ (A i : Set E))
    {S : Set E} (hs : IsCompact S) (hb : ∀ i, (A i : Set E) ⊆ S) :
    Tendsto (fun i => μ (A i : Set E)) atTop (𝓝 (μ (K : Set E))) := by
  have he := moving_section_ae μ ha hc (F := fun _ => id) (G := id)
    (Eventually.of_forall fun _ _ => tendsto_const_nhds)
    (continuous_const (y := (1:ℝ)))
  simp only [ENNReal.ofReal_one] at he
  have ht := tendsto_lintegral_of_dominated_convergence (μ := μ)
    (F := fun i => (A i : Set E).indicator (fun _ => (1:ℝ≥0∞)))
    (S.indicator (fun _ => (1:ℝ≥0∞)))
    (fun i => measurable_const.indicator (A i).isCompact.measurableSet)
    (fun i => Eventually.of_forall (fun x => by
      by_cases hx : x ∈ (A i : Set E)
      · rw [indicator_of_mem hx,indicator_of_mem (hb i hx)]
      rw [indicator_of_notMem hx]
      exact bot_le))
    (by rw [lintegral_indicator hs.measurableSet,setLIntegral_one]; exact hs.measure_lt_top.ne) he
  simpa only [lintegral_indicator (A _).isCompact.measurableSet,
    lintegral_indicator K.isCompact.measurableSet,setLIntegral_one] using ht

end P21481
