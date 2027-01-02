import P21481.SiteStationary
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → E) (w : ι → ℝ)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] [Nontrivial E]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] (ν : Measure ι) [IsProbabilityMeasure ν]

theorem site_pushforward :
    ∃ v, (rankLaw μ).map (gradient (siteEnvelope p v)) = ν.map p := by
  have := rankLaw_probability μ
  let a : ι → ℝ := fun i => ν.real {i}
  have hs : ∑ i, a i = 1 := by simp [a]
  obtain ⟨v,hv⟩ := site_minimum p μ a (fun _ => measureReal_nonneg) hs
  refine ⟨v,?_⟩
  ext s hS
  let f : E → ℝ := s.indicator (fun _ => 1)
  have hf : ∀ y, |f y| ≤ 1 := by
    intro y
    by_cases hy : y ∈ s <;> simp [f,hy]
  have hm : Measurable f := measurable_const.indicator hS
  have hp : Measurable p := measurable_of_finite _
  have h : (∫ x, f x ∂(rankLaw μ).map (gradient (siteEnvelope p v))) =
      ∫ x, f x ∂ν.map p := by
    rw [integral_map (gradient_measurable _).aemeasurable hm.aestronglyMeasurable,
      integral_map hp.aemeasurable hm.aestronglyMeasurable,
      site_stationary p v μ a hv f hf,integral_fintype Integrable.of_finite]
    simp only [a,smul_eq_mul]
  unfold f at h
  erw [integral_indicator_one hS,integral_indicator_one hS] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

end P21481
