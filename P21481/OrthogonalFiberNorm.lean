import P21481.AxisStretch
import P21481.ScaleMeasure
open MeasureTheory Measure Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem orthogonal_fiber_norm (V : Submodule ℝ E) (e : V) (he : ‖e‖ = 1) (v : V) (w : Vᗮ) :
    ‖(v:E) + ‖v‖ • (w:E)‖ = ‖v‖ * ‖(e:E)+(w:E)‖ := by
  have h₁ : ⟪(v:E), ‖v‖ • (w:E)⟫ = 0 := by
    rw [real_inner_smul_right,w.property _ v.property,mul_zero]
  have h₂ : ⟪(e:E),(w:E)⟫ = 0 := w.property _ e.property
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,pow_two,pow_two,pow_two,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h₁,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h₂,norm_smul,
    Real.norm_of_nonneg (norm_nonneg _),show ‖(e:E)‖ = 1 from he,show ‖(v:E)‖ = ‖v‖ from rfl]
  ring
end P21481
