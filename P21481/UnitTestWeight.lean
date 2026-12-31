import P21481.UnitProjection
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


theorem unit_test_weight (D L : E ≃ₗ[ℝ] E) (s : ℝ) (f : E → ℝ≥0∞) :
    ∫⁻ x, f x ∂(ENNReal.ofReal (s / volumeFactor L) • (singularRadialMeasure μ).map D) =
      ENNReal.ofReal ((ENNReal.ofReal s * angularMoment μ D.toLinearMap).toReal /
        volumeFactor L) * ∫⁻ x, f x ∂unitProjection μ D := by
  obtain ⟨hp,hf⟩ := angular_moment_bounds μ D
  rw [unitProjection,lintegral_smul_measure,lintegral_smul_measure,smul_eq_mul,smul_eq_mul,
    ENNReal.ofReal_div_of_pos (volumeFactor_pos L),ENNReal.ofReal_div_of_pos (volumeFactor_pos L),
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf),
    show ENNReal.ofReal s * angularMoment μ D.toLinearMap / ENNReal.ofReal (volumeFactor L) =
      ENNReal.ofReal s / ENNReal.ofReal (volumeFactor L) * angularMoment μ D.toLinearMap by
      rw [div_eq_mul_inv,div_eq_mul_inv,mul_right_comm], mul_assoc (ENNReal.ofReal s / _),← mul_assoc (angularMoment μ D.toLinearMap),
    ENNReal.mul_inv_cancel hp.ne' hf,one_mul]
end P21481
