import P21481.PairedVolume
import P21481.ScaleMeasure
import P21481.VolumeFactor
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [MeasurableSpace E] [BorelSpace E]

theorem paired_set_volume (μ : Measure E) [μ.IsAddHaarMeasure]
    (L T : E ≃ₗ[ℝ] E) {h : ℝ} (hh : 0 < h)
    (hp : ∀ x y : E, ⟪L y,T x⟫ = h * ⟪y,x⟫) (A B : Set E) :
    μ (L '' A) * μ (T '' B) = ENNReal.ofReal (h^Module.finrank ℝ E) * (μ A * μ B) := by
  rw [scaled_slope_measure,scaled_slope_measure,← paired_volume T L hh hp,
    ENNReal.ofReal_mul (volumeFactor_pos L).le]
  ac_rfl

theorem radial_half_section (μ : Measure E) [μ.IsAddHaarMeasure]
    {D S : Set E} {u : E → ℝ} (hs : S ⊆ D) (hv : Convex ℝ S) (hz : (0:E) ∈ S)
    (ho : IsOpen S)
    (he : ∀ A ⊆ D, MeasurableSet A → μ (slopeImage D u A) = singularRadialMeasure μ A) :
    singularRadialMeasure μ S = 2 * μ (slopeImage D u ((1/2:ℝ) • S)) := by
  have ht : (1/2:ℝ) • S ⊆ D := by
    rintro _ ⟨x,hx,rfl⟩
    apply hs
    simpa using hv hx hz (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hm : MeasurableSet ((1/2:ℝ) • S) :=
    (Homeomorph.smulOfNeZero (1/2:ℝ) (by norm_num)).measurableEmbedding.measurableSet_image.mpr
      ho.measurableSet
  rw [he _ ht hm,radial_smul μ (by norm_num) ho.measurableSet,← mul_assoc,
    show (2:ℝ≥0∞) * ENNReal.ofReal (1/2) = 1 by
      rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num)]; norm_num,one_mul]

end P21481
