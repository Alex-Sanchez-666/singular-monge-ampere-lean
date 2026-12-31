import P21481.JointTest
import P21481.RadialPowerSubstitution
import P21481.HomogeneousPairAE
import P21481.PolarUnit
import P21481.SingularPolar
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem joint_ray (K : NonemptyCompacts E) {d : ℕ} (hd : 0 < d)
    (F : ℝ × E → ℝ≥0∞) {θ : E} (hθ : ‖θ‖ = 1) :
    ∫⁻ r in Ioi (0:ℝ), jointTest K d F (r • θ) =
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (((d+1:ℝ) / bodyGain K θ 0) * d * t^(d-1)) *
        F (t,θ) := by
  have hu : polarUnit θ = θ := by simp [polarUnit,hθ]
  by_cases hh : 0 < bodyGain K θ 0
  · have ha : 0 < (d+1:ℝ) / bodyGain K θ 0 := by positivity
    refine Eq.trans ?_ (radial_power_substitution hd ha (fun t => F (t,θ)))
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hp := mem_Ioi.mp hr
    simp [jointTest,polarUnit_scale hp,hu,hh,norm_smul,hθ,Real.norm_of_nonneg hp.le]
  · apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hp := mem_Ioi.mp hr
    have hn : ((d+1:ℝ) / bodyGain K θ 0) * d * r^(d-1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hh))
        (by positivity)) (by positivity)
    simp [jointTest,polarUnit_scale hp,hu,hh,ENNReal.ofReal_of_nonpos hn]

end P21481
