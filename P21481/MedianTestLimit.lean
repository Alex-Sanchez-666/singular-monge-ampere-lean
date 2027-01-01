import P21481.MedianZoomTest
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem median_test_limit {d : ℕ} {u : E → ℝ} {R : ℝ}
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {a : ι → ℝ}
    (hl : TendstoLocallyUniformly (fun i => medianZoom d u (a i)) (medianProfile d R) l)
    (g : E → ℝ) (hg : Continuous g) {C : ℝ} (hb : ∀ x, ‖g x‖ ≤ C) :
    Tendsto (fun i => ∫ y, g y ∂(rankLaw μ).map (medianZoom d u (a i))) l
      (𝓝 (∫ y, g y ∂(rankLaw μ).map (medianProfile d R))) := by
  let _ := rankLaw_probability μ
  simp_rw [integral_map (medianZoom_measurable _ _ _).aemeasurable hg.aestronglyMeasurable,
    integral_map (medianProfile_measurable _ _).aemeasurable hg.aestronglyMeasurable]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · exact Eventually.of_forall fun i => (hg.measurable.comp (medianZoom_measurable _ _ _)).aestronglyMeasurable
  · exact Eventually.of_forall fun i => Eventually.of_forall fun x => hb _
  · exact integrable_const _
  exact Eventually.of_forall fun x => hg.continuousAt.tendsto.comp
    (hl.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x))
end P21481
