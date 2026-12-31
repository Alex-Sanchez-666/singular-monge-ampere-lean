import P21481.HeightIntegralDilate
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integrated_volume_scale (μ : Measure E) [μ.IsAddHaarMeasure]
    (T L : E ≃ₗ[ℝ] E) {t : ℝ} (ht : 0 < t)
    (hp : ∀ x y, ⟪L y,T x⟫ = t * ⟪y,x⟫) (u : E → ℝ) (v : ℝ) :
    (∫⁻ w in Ioo 0 (t*v), μ (sectionAt univ u w)) = ENNReal.ofReal t *
      (ENNReal.ofReal (volumeFactor L) *
        ∫⁻ w in Ioo 0 v, μ (sectionAt univ (fun z => u (T z) / t) w)) := by
  have hm (f : E → ℝ) : Monotone (fun w => μ (sectionAt univ f w)) :=
    fun _ _ hw => measure_mono (sectionAt_mono hw)
  rw [height_integral_dilate ht v (hm u).measurable,
    ← lintegral_const_mul _ (hm (fun z => u (T z) / t)).measurable]
  congr 1
  apply lintegral_congr
  intro w
  have he := sectionAt_coord_change T L ht hp univ u w
  rw [preimage_univ] at he
  rw [he,← scaled_slope_measure μ L,Set.image_preimage_eq _ L.surjective]

end P21481
