import P21481.DilationScalar
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem dilation_integral (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ≥0∞}
    (hm : Measurable f) (hf : (∫⁻ x, f x ∂μ) ≠ ∞) (n : ℕ)
    (hh : ∀ x, f ((1+(n:ℝ)⁻¹) • x) ≤ f x) :
    (∫⁻ x, (n:ℝ≥0∞) * (f x - f ((1+(n:ℝ)⁻¹) • x)) ∂μ) ≤
      (Module.finrank ℝ E:ℝ≥0∞) * ∫⁻ x, f x ∂μ := by
  let c := 1 + (n:ℝ)⁻¹
  let d := Module.finrank ℝ E
  let I := ∫⁻ x, f x ∂μ
  have hc : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  have hp := zero_lt_one.trans_le hc
  have hs : Measurable (fun x : E => c • x) := by fun_prop
  have h := lintegral_map (μ := μ) hm hs
  rw [μ.map_addHaar_smul hp.ne',lintegral_smul_measure,
    abs_of_pos (inv_pos.mpr (pow_pos hp _)),smul_eq_mul] at h
  have hg : Measurable (fun x => f (c • x)) := hm.comp hs
  rw [lintegral_const_mul _ (show Measurable (fun x => f x - f (c • x)) from hm.sub hg),lintegral_sub hg
    (ne_top_of_le_ne_top hf (lintegral_mono hh)) (Eventually.of_forall hh),← h]
  have he : I - ENNReal.ofReal (c^d)⁻¹ * I ≤ ENNReal.ofReal (1-(c^d)⁻¹)*I := by
    rw [tsub_le_iff_right,← add_mul,← ENNReal.ofReal_add
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ hc))) (by positivity),
      sub_add_cancel,ENNReal.ofReal_one,one_mul]
  refine (mul_le_mul_of_nonneg_left he (show 0 ≤ (n:ℝ≥0∞) from zero_le)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ zero_le
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (dilation_scalar n d)

end P21481
