import P21481.AngularUnitAE
import P21481.RayCutMoment
import P21481.CutIntegral
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]

theorem cutIntegral_norm {W : Submodule ℝ E} {ρ α : Measure E}
    (h : AngularRepresentation W ρ α) (R : E → ℝ≥0∞) :
    cutIntegral α R (fun x => ENNReal.ofReal ‖x‖) = (∫⁻ θ, R θ ^ 2 ∂α) / 2 := by
  rw [div_eq_mul_inv,← lintegral_mul_const' _ _ (by norm_num)]
  apply lintegral_congr_ae
  filter_upwards [angular_unit_ae h] with θ hθ
  rw [← div_eq_mul_inv,← ray_cut_moment]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  by_cases ht : ENNReal.ofReal r < R θ
  · have hh : r ∈ {t : ℝ | ENNReal.ofReal t < R θ} := ht
    rw [indicator_of_mem hh,indicator_of_mem hh,norm_smul,hθ,mul_one,
      Real.norm_eq_abs,abs_of_pos (show 0 < r from hr)]
  have hh : r ∉ {t : ℝ | ENNReal.ofReal t < R θ} := ht
  rw [indicator_of_notMem hh,indicator_of_notMem hh]

end P21481
