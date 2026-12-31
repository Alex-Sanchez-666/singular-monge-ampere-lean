import P21481.WeightedVarianceOfSmoothGlobal
import P21481.GradientHessian
open Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


omit [MeasurableSpace E] [BorelSpace E] in
theorem coordinate_gradient (a : E) {Z : E → E} {x : E} (hz : DifferentiableAt ℝ Z x) :
    gradient (fun y => ⟪a,Z y⟫) x = LinearMap.adjoint (fderiv ℝ Z x).toLinearMap a := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left,LinearMap.adjoint_inner_left]
  exact congrArg (fun L : E →L[ℝ] ℝ => L v) ((innerSL ℝ a).hasFDerivAt.comp x hz.hasFDerivAt).fderiv

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem coordinate_norm_sum {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (x : E) :
    ENNReal.ofReal (‖x‖^2) = ∑ i, ENNReal.ofReal (⟪b i,x⟫^2) := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  have h := b.sum_inner_mul_inner x x
  simp_rw [real_inner_comm (b _) x] at h
  simpa [sq,real_inner_self_eq_norm_sq] using congrArg ENNReal.ofReal h.symm

omit [MeasurableSpace E] [BorelSpace E] in
theorem coordinate_trace_sum {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E)
    (J T : E →ₗ[ℝ] E) (hp : ∀ v, 0 ≤ ⟪v,T v⟫) :
    (∑ i, ENNReal.ofReal ⟪LinearMap.adjoint J (b i), T (LinearMap.adjoint J (b i))⟫) =
      ENNReal.ofReal (LinearMap.trace ℝ E (J.comp (T.comp (LinearMap.adjoint J)))) := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hp _),LinearMap.trace_eq_sum_inner _ b]
  simp only [LinearMap.comp_apply,LinearMap.adjoint_inner_left]

end P21481
