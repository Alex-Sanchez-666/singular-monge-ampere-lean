import P21481.HomogeneousPairAE
import P21481.PolarUnit
import P21481.SingularPolar
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem direction_cutoff_integral (μ : Measure E) [μ.IsAddHaarMeasure]
    {H : E → ℝ} (hH : Measurable H) :
    singularRadialMeasure μ {x | ‖x‖ < H (polarUnit x)} =
      sphereFactor μ * ∫⁻ θ, ENNReal.ofReal (H (θ:E)) ∂μ.toSphere := by
  let A := {x | ‖x‖ < H (polarUnit x)}
  have hu : Measurable (polarUnit : E → E) := by unfold polarUnit; fun_prop
  have ha : MeasurableSet A := measurableSet_lt measurable_norm (hH.comp hu)
  change singularRadialMeasure μ A = _
  rw [← lintegral_indicator_one ha, singular_polar_integral μ _ (measurable_one.indicator ha)]
  congr 1
  apply lintegral_congr
  intro θ
  have he : EqOn (fun r : ℝ => A.indicator (1 : E → ℝ≥0∞) (r • (θ:E)))
      ((Iio (H (θ:E))).indicator (1 : ℝ → ℝ≥0∞)) (Ioi 0) := by
    intro r hr
    have hp := mem_Ioi.mp hr
    have hu' : polarUnit (θ:E) = θ := by simp [polarUnit]
    simp [Set.indicator,A,polarUnit_scale hp,hu',norm_smul,Real.norm_of_nonneg hp.le]
  rw [setLIntegral_congr_fun measurableSet_Ioi he,lintegral_indicator_one measurableSet_Iio,
    Measure.restrict_apply measurableSet_Iio,inter_comm,Ioi_inter_Iio,Real.volume_Ioo,sub_zero]

end P21481
