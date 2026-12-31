import P21481.UnitProjection
import P21481.ProjectedTestDilation
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


omit [Nontrivial E] in
theorem unit_test_dilation (D : E ≃ₗ[ℝ] E) {R : ℝ} (hR : 0 < R)
    (f : E → ℝ≥0∞) (hf : Measurable f) :
    ENNReal.ofReal R * (∫⁻ x, f (R • x) ∂unitProjection μ D) =
      ∫⁻ x, f x ∂unitProjection μ D := by
  rw [unitProjection,lintegral_smul_measure,lintegral_smul_measure,smul_eq_mul,smul_eq_mul,
    projected_test_dilation μ D hR f hf,mul_left_comm,← mul_assoc (ENNReal.ofReal R),
    ← ENNReal.ofReal_mul hR.le,mul_inv_cancel₀ hR.ne',ENNReal.ofReal_one,one_mul]

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem pole_ray_dilation {R : ℝ} (hR : 0 < R) (f : E → ℝ≥0∞) (hf : Measurable f) (e : E) :
    ENNReal.ofReal R * (∫⁻ r in Ioi (0:ℝ), f (R • r • e) ∂volume) =
      ∫⁻ r in Ioi (0:ℝ), f (r • e) ∂volume := by
  simp_rw [smul_comm R _ e]
  rw [ray_dilate f hf e hR,← mul_assoc,← ENNReal.ofReal_mul hR.le,mul_inv_cancel₀ hR.ne',
    ENNReal.ofReal_one,one_mul]
end P21481
