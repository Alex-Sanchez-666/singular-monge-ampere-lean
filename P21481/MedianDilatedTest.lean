import P21481.MedianTestLimit
import P21481.MedianProfileDilate
import P21481.MedianProfileLaw
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

theorem median_dilated_test {d : ℕ} (hd : Module.finrank ℝ E = d)
    {u : E → ℝ} {R s : ℝ} (hr : 0 < R) (hs : 0 < s)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {a : ι → ℝ}
    (hl : TendstoLocallyUniformly (fun i => medianZoom d u (a i)) (medianProfile d R) l)
    (g : E → ℝ) (hg : Continuous g) {C : ℝ} (hb : ∀ x, ‖g x‖ ≤ C) :
    Tendsto (fun i => ∫ x, g (medianZoom d u (a i) ((s^d) • x)) ∂rankLaw μ) l
      (𝓝 (∫ y, g y ∂ProbabilityTheory.cond μ (closedBall 0 (R*s)))) := by
  let _ := rankLaw_probability μ
  have hp : 0 < d := by rw [← hd]; exact Module.finrank_pos
  rw [← median_profile_law μ hd (mul_pos hr hs),
    integral_map (medianProfile_measurable _ _).aemeasurable hg.aestronglyMeasurable]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · exact Eventually.of_forall fun i => (hg.measurable.comp
      ((medianZoom_measurable _ _ _).comp (measurable_const_smul _))).aestronglyMeasurable
  · exact Eventually.of_forall fun i => Eventually.of_forall fun x => hb _
  · exact integrable_const _
  refine Eventually.of_forall fun x => ?_
  rw [← median_profile_dilate hp R hs]
  exact hg.continuousAt.tendsto.comp
    (hl.tendstoLocallyUniformlyOn.tendsto_at (mem_univ _))
end P21481
