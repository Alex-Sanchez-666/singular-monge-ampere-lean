import P21481.MedianDensityChange
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [Nontrivial E] in
theorem median_ball_change (μ : Measure E) [μ.IsAddHaarMeasure] (m : E)
    (g : E → ℝ) {s : ℝ} (hs : 0 < s) (R : ℝ) :
    (∫ x in ball (0:E) R, g (m+s • x) ∂μ) =
      (s^Module.finrank ℝ E)⁻¹ * ∫ y in ball m (s*R), g y ∂μ := by
  rw [μ.setIntegral_comp_smul_of_pos (fun y => g (m+y)) _ hs,
    _root_.smul_ball hs.ne',smul_zero,Real.norm_of_nonneg hs.le,smul_eq_mul]
  congr 1
  rw [← integral_indicator measurableSet_ball,← integral_indicator measurableSet_ball,
    ← integral_add_left_eq_self m (μ:=μ) (f:=(ball m (s*R)).indicator g)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have he : m+x ∈ ball m (s*R) ↔ x ∈ ball (0:E) (s*R) := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,mem_ball_zero_iff]
  dsimp only
  by_cases hx : x ∈ ball (0:E) (s*R)
  · rw [indicator_of_mem hx,indicator_of_mem (he.mpr hx)]
  rw [indicator_of_notMem hx,indicator_of_notMem (mt he.mp hx)]
end P21481
