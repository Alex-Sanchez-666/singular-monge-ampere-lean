import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem height_integral_dilate {t : ℝ} (ht : 0 < t) (v : ℝ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w in Ioo 0 (t*v), f w) = ENNReal.ofReal t * ∫⁻ w in Ioo 0 v, f (t*w) := by
  have hp : (fun w : ℝ => t • w) ⁻¹' Ioo 0 (t*v) = Ioo 0 v := by
    ext w
    simp [smul_eq_mul,mul_pos_iff_of_pos_left ht,mul_lt_mul_iff_right₀ ht]
  have h := setLIntegral_map (μ := (volume : Measure ℝ)) (s := Ioo 0 (t*v))
    measurableSet_Ioo hf (measurable_const_smul t)
  rw [volume.map_addHaar_smul ht.ne',hp,Measure.restrict_smul,lintegral_smul_measure] at h
  simp only [Module.finrank_self,pow_one,abs_inv,abs_of_pos ht,smul_eq_mul] at h
  rw [← h,← mul_assoc,← ENNReal.ofReal_mul ht.le,mul_inv_cancel₀ ht.ne',
    ENNReal.ofReal_one,one_mul]

end P21481
