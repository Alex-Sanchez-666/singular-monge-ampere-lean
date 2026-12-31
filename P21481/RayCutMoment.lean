import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import P21481.CutIntegral
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace P21481

theorem ray_cut_moment (R : ℝ≥0∞) :
    (∫⁻ r in Ioi (0:ℝ), {t : ℝ | ENNReal.ofReal t < R}.indicator
      ENNReal.ofReal r ∂volume) = R^2 / 2 := by
  by_cases ht : R = ∞
  · subst R
    have hl : ∞ ≤ ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r ∂volume := by
      calc
        ∞ = ∫⁻ _ in Ioi (1:ℝ), (1:ℝ≥0∞) ∂volume := by rw [setLIntegral_one,Real.volume_Ioi]
        _ ≤ ∫⁻ r in Ioi (1:ℝ), ENNReal.ofReal r ∂volume := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
          simpa using ENNReal.ofReal_le_ofReal (le_of_lt (show 1 < r from hr))
        _ ≤ _ := lintegral_mono_set (Ioi_subset_Ioi zero_le_one)
    simp [ENNReal.ofReal_lt_top,top_unique hl]
    rw [div_eq_mul_inv,ENNReal.top_mul (by norm_num)]
  by_cases hz : R = 0
  · subst R
    simp
  have hp := ENNReal.toReal_pos hz ht
  have he : {t : ℝ | ENNReal.ofReal t < R} = Iio R.toReal := by
    ext t
    simp only [mem_ofPred_eq,mem_Iio]
    conv_lhs => rhs; rw [← ENNReal.ofReal_toReal ht]
    exact ENNReal.ofReal_lt_ofReal_iff hp
  rw [he,lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    inter_comm,Ioi_inter_Iio,Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hi : Integrable (fun x : ℝ => x) (volume.restrict (Ioc 0 R.toReal)) :=
    (continuous_id.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) R.toReal)] (fun x => x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using hr.1.le
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,← intervalIntegral.integral_of_le hp.le,
    integral_id]
  norm_num [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2),ENNReal.ofReal_pow hp.le,ENNReal.ofReal_toReal ht]

end P21481
