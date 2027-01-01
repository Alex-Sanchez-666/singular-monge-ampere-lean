import P21481.GradientRegions
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

omit [InnerProductSpace ℝ E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] in
theorem median_cond_ball (ν : Measure E) {r : ℝ} (hs : ν (sphere 0 r) = 0) :
    ProbabilityTheory.cond ν (closedBall 0 r) = ProbabilityTheory.cond ν (ball 0 r) := by
  have he : closedBall (0:E) r =ᵐ[ν] ball 0 r := by
    have hn : ∀ᵐ x ∂ν, x ∉ sphere (0:E) r := by rw [ae_iff]; simpa only [not_not,Set.ofPred_mem_eq] using hs
    filter_upwards [hn] with x hx
    apply propext
    rw [mem_closedBall,mem_ball]
    exact ⟨fun h => h.lt_of_ne (by simpa only [mem_sphere] using hx),le_of_lt⟩
  rw [ProbabilityTheory.cond,ProbabilityTheory.cond,measure_congr he,Measure.restrict_congr_set he]
end P21481
