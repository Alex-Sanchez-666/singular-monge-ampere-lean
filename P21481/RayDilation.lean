import P21481.SingularPolar
import P21481.ScaleMeasure
open Set Metric MeasureTheory
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem ray_dilate (f : E → ℝ≥0∞) (hf : Measurable f) (y : E)
    {a : ℝ} (ha : 0 < a) :
    ∫⁻ r in Ioi (0:ℝ), f (r • (a • y)) ∂volume =
      ENNReal.ofReal a⁻¹ * ∫⁻ r in Ioi (0:ℝ), f (r • y) ∂volume := by
  have hp : (fun r : ℝ => a • r) ⁻¹' Ioi (0:ℝ) = Ioi 0 := by
    ext r
    simp [smul_eq_mul,mul_pos_iff_of_pos_left ha]
  have h := setLIntegral_map (μ:=(volume : Measure ℝ)) measurableSet_Ioi
    (hf.comp (show Measurable (fun r : ℝ => r • y) by fun_prop)) (measurable_const_smul a)
    (s:=Ioi (0:ℝ))
  rw [volume.map_addHaar_smul ha.ne', hp, Measure.restrict_smul, lintegral_smul_measure] at h
  simpa only [Module.finrank_self,pow_one,abs_inv,abs_of_pos ha,Function.comp_apply,
    smul_eq_mul,mul_smul,smul_comm a] using h.symm
end P21481
