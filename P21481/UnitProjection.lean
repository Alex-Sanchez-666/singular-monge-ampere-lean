import P21481.AngularMomentBounds
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


noncomputable def unitProjection (D : E ≃ₗ[ℝ] E) :=
  (angularMoment μ D.toLinearMap)⁻¹ • (singularRadialMeasure μ).map D

theorem unit_projection_mass (D : E ≃ₗ[ℝ] E) :
    unitProjection μ D (ball 0 1) = 1 := by
  obtain ⟨hp,hf⟩ := angular_moment_bounds μ D
  rw [unitProjection,Measure.smul_apply,smul_eq_mul,← moment_as_projected_mass,
    ENNReal.inv_mul_cancel hp.ne' hf]

theorem unit_projection_small (D : E ≃ₗ[ℝ] E) (A : Set E) {c : ℝ≥0∞}
    (h : (singularRadialMeasure μ).map D A ≤ c * angularMoment μ D.toLinearMap) :
    unitProjection μ D A ≤ c := by
  obtain ⟨hp,hf⟩ := angular_moment_bounds μ D
  rw [unitProjection,Measure.smul_apply,smul_eq_mul]
  apply (mul_le_mul_of_nonneg_left h bot_le).trans_eq
  rw [mul_left_comm,ENNReal.inv_mul_cancel hp.ne' hf,mul_one]
end P21481
