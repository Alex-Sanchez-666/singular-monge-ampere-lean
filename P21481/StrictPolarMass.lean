import P21481.BodyGainRadial
import P21481.BodyGainRank
import P21481.AngularRepresentation
open TopologicalSpace MeasureTheory Metric Set Filter
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem strict_polar_mass {W : Submodule ℝ E} {ρ α : Measure E}
    (h : AngularRepresentation W ρ α) (K : NonemptyCompacts E) {v : ℝ} (hv : 0 < v) :
    ρ {x | bodyGain K x 0 < v} =
      ∫⁻ θ, ENNReal.ofReal v / ENNReal.ofReal (bodyGain K θ 0) ∂α := by
  let S := {x | bodyGain K x 0 < v}
  have hm : MeasurableSet S :=
    measurableSet_lt (bodyGain_rank_continuous K 0).measurable measurable_const
  rw [← lintegral_indicator_one hm,h.2.2.2 _ (measurable_one.indicator hm)]
  apply lintegral_congr
  intro θ
  have hs (r : ℝ) (hr : r ∈ Ioi (0:ℝ)) : r • θ ∈ S ↔ r * bodyGain K θ 0 < v := by
    change bodyGain K (r • θ) 0 < v ↔ _
    rw [bodyGain_radial K θ (le_of_lt hr) 0,sub_zero]
  by_cases hp : 0 < bodyGain K θ 0
  · have he : EqOn (fun r : ℝ => S.indicator (1 : E → ℝ≥0∞) (r • θ))
        ((Iio (v / bodyGain K θ 0)).indicator (1 : ℝ → ℝ≥0∞)) (Ioi (0:ℝ)) := by
      intro r hr
      simp only [indicator,hs r hr,mem_Iio,lt_div_iff₀ hp,Pi.one_apply]
    rw [setLIntegral_congr_fun measurableSet_Ioi he,lintegral_indicator_one measurableSet_Iio,
      Measure.restrict_apply measurableSet_Iio,inter_comm,Ioi_inter_Iio,Real.volume_Ioo,
      sub_zero, ENNReal.ofReal_div_of_pos hp]
  have he : EqOn (fun r : ℝ => S.indicator (1 : E → ℝ≥0∞) (r • θ))
      (1 : ℝ → ℝ≥0∞) (Ioi (0:ℝ)) := by
    intro r hr
    exact indicator_of_mem ((hs r hr).mpr
      ((mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr) (le_of_not_gt hp)).trans_lt hv)) _
  rw [setLIntegral_congr_fun measurableSet_Ioi he]
  simp only [Pi.one_apply]
  rw [setLIntegral_one,Real.volume_Ioi,
    ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hp),div_eq_mul_inv,ENNReal.inv_zero,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hv).ne']

end P21481
