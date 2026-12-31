import P21481.UnitProjection
import P21481.ProjectedEven
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


omit [Nontrivial E] in
theorem unit_even_identity (D : E ≃ₗ[ℝ] E) {f : E → ℝ} (hf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) :
    ∫⁻ x, ENNReal.ofReal (f x + f (-x)) ∂unitProjection μ D =
      2 * ∫⁻ x, ENNReal.ofReal (f x) ∂unitProjection μ D := by
  simp_rw [ENNReal.ofReal_add (hn _) (hn _)]
  rw [unitProjection,lintegral_smul_measure,lintegral_smul_measure,smul_eq_mul,smul_eq_mul,
    projected_even_test μ D (fun x => ENNReal.ofReal (f x)) hf.ennreal_ofReal,mul_left_comm]
end P21481
