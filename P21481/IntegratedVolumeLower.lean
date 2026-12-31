import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open scoped Pointwise

theorem integrated_volume_lower (μ : Measure E) [μ.IsAddHaarMeasure]
    {u : E → ℝ} (hn : ∀ z, 0 ≤ u z) {v : ℝ} (hv : 0 < v) :
    ENNReal.ofReal ((1/2:ℝ) ^ Module.finrank ℝ E) * μ (sectionAt univ u v) *
      ENNReal.ofReal (v/2) ≤ ∫⁻ w in Ioo 0 v, μ (sectionAt univ u w) := by
  let S := (1/2:ℝ) • sectionAt univ u v
  have he : (∫⁻ _w in Ioo (v/2) v, μ S) =
      ENNReal.ofReal ((1/2:ℝ) ^ Module.finrank ℝ E) * μ (sectionAt univ u v) *
        ENNReal.ofReal (v/2) := by
    unfold S
    rw [setLIntegral_const,Real.volume_Ioo,show v - v/2 = v/2 by ring,
      μ.addHaar_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  rw [← he]
  have hs : Ioo (v/2) v ⊆ Ioo 0 v := Ioo_subset_Ioo (by positivity) le_rfl
  refine le_trans ?_ (lintegral_mono_set hs)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
  apply measure_mono
  rintro _ ⟨y,hy,rfl⟩ z hz
  rw [real_inner_smul_left]
  linarith [hy z hz,hn z,hw.1]

end P21481
