import P21481.CutIntegral
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]

theorem ray_cut_mass (R : ℝ≥0∞) :
    (∫⁻ r in Ioi (0:ℝ), {t : ℝ | ENNReal.ofReal t < R}.indicator
      (fun _ => (1 : ℝ≥0∞)) r ∂volume) = R := by
  by_cases ht : R = ∞
  · subst R
    simp [ENNReal.ofReal_lt_top,Real.volume_Ioi]
  by_cases hz : R = 0
  · subst R
    simp
  have hp := ENNReal.toReal_pos hz ht
  have he : {t : ℝ | ENNReal.ofReal t < R} = Iio R.toReal := by
    ext t
    simp only [mem_ofPred_eq,mem_Iio]
    conv_lhs => rhs; rw [← ENNReal.ofReal_toReal ht]
    exact ENNReal.ofReal_lt_ofReal_iff hp
  rw [he,lintegral_indicator measurableSet_Iio,setLIntegral_one,
    Measure.restrict_apply measurableSet_Iio,inter_comm,Ioi_inter_Iio,Real.volume_Ioo,
    sub_zero,ENNReal.ofReal_toReal ht]

theorem cutIntegral_one (α : Measure E) (R : E → ℝ≥0∞) :
    cutIntegral α R (fun _ => 1) = ∫⁻ θ, R θ ∂α := by
  exact lintegral_congr (fun θ => ray_cut_mass (R θ))

end P21481
