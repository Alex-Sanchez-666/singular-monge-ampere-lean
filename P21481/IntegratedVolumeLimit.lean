import P21481.MovingBodyMass
import P21481.CutoffLemma
import P21481.CompactTestLimit
import P21481.BodyGainLimit
import P21481.BodyGainRank
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem section_volume_limit (μ : Measure E) [μ.IsAddHaarMeasure]
    {u : ℕ → E → ℝ} (hn : ∀ i z, 0 ≤ u i z)
    {C : ℝ} (hb : ∀ i, sectionAt univ (u i) 1 ⊆ closedBall (0:E) C)
    {A : ℕ → NonemptyCompacts E} {K : NonemptyCompacts E}
    {v : ℝ} (hv : 0 < v) (ha : ∀ i, (A i : Set E) = sectionAt univ (u i) v)
    (ht : Tendsto A atTop (𝓝 K)) :
    Tendsto (fun i => μ (sectionAt univ (u i) v)) atTop (𝓝 (μ (K : Set E))) := by
  have hc (i : ℕ) : Convex ℝ (A i : Set E) := by rw [ha]; exact sectionAt_convex _ _ _
  have hs (i : ℕ) : (A i : Set E) ⊆ closedBall (0:E) (max 1 v * C) := by
    rw [ha]
    exact section_height_bound (fun z _ => hn i z) (hb i) hv
  simpa only [ha] using moving_body_mass μ ht hc (isCompact_closedBall _ _) hs

theorem integrated_volume_limit (μ : Measure E) [μ.IsAddHaarMeasure]
    {u : ℕ → E → ℝ} (hn : ∀ i z, 0 ≤ u i z)
    {C : ℝ} (hb : ∀ i, sectionAt univ (u i) 1 ⊆ closedBall (0:E) C)
    (A : ℕ → ℝ → NonemptyCompacts E) (B : ℝ → NonemptyCompacts E)
    (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t)))
    {v : ℝ} (hv : 0 < v) :
    Tendsto (fun i => ∫⁻ w in Ioo 0 v, μ (sectionAt univ (u i) w)) atTop
      (𝓝 (∫⁻ w in Ioo 0 v, μ (B w : Set E))) := by
  let S := closedBall (0:E) (max 1 v * C)
  have hm (i : ℕ) : Monotone (fun w => μ (sectionAt univ (u i) w)) :=
    fun _ _ hw => measure_mono (sectionAt_mono hw)
  refine tendsto_lintegral_of_dominated_convergence (fun _ => μ S)
    (fun i => (hm i).measurable) ?_ ?_ ?_
  · intro i
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    exact (hm i hw.2.le).trans (measure_mono
      (section_height_bound (fun z _ => hn i z) (hb i) hv))
  · rw [setLIntegral_const,Real.volume_Ioo]
    exact ENNReal.mul_ne_top (isCompact_closedBall _ _).measure_lt_top.ne ENNReal.ofReal_ne_top
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
  exact section_volume_limit μ hn hb hw.1 (fun i => ha i w hw.1) (hA w hw.1)

end P21481
