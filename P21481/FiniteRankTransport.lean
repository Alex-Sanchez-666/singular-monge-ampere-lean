import P21481.SitePushforward
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → E) (w : ι → ℝ)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] [Nontrivial E]

theorem finite_rank_transport [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (ν : Measure ι) [IsProbabilityMeasure ν] :
    ∃ u : E → ℝ, ConvexOn ℝ univ u ∧ u 0 = 0 ∧
      (rankLaw μ).map (gradient u) = ν.map p := by
  obtain ⟨v,hv⟩ := site_pushforward p μ ν
  let U := siteEnvelope p v
  refine ⟨fun x => U x - U 0,?_,sub_self _,?_⟩
  · simp only [sub_eq_add_neg]
    exact (site_convex p v convex_univ).add_const (-U 0)
  have he : gradient (fun x => U x - U 0) = gradient U := by
    funext x
    unfold gradient
    rw [fderiv_sub_const]
  rw [he]
  exact hv

/-- This formulation applies directly to finite-valued approximations
of a random variable with arbitrary source law. -/
theorem finite_range_transport {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (q : Ω → E) (hq : Measurable q) (hr : (range q).Finite) :
    ∃ u : E → ℝ, ConvexOn ℝ univ u ∧ u 0 = 0 ∧
      (rankLaw μ).map (gradient u) = ν.map q := by
  let := hr.fintype
  let r := Set.rangeFactorization q
  have hm : Measurable r := hq.subtype_mk
  have : IsProbabilityMeasure (ν.map r) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have := nonempty_of_isProbabilityMeasure (ν.map r)
  obtain ⟨u,hu,hz,h⟩ := finite_rank_transport (fun z : range q => z.val) μ (ν.map r)
  rw [Measure.map_map measurable_subtype_coe hm] at h
  exact ⟨u,hu,hz,h⟩

end P21481
