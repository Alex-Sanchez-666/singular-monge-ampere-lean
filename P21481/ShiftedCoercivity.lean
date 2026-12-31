import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem shifted_right_inverse {C T : E →ₗ[ℝ] E} {δ : ℝ}
    (ht : ∀ v, T (C v + δ • v) = v) (x : E) : C (T x) + δ • T x = x := by
  let D : E →ₗ[ℝ] E := C + δ • LinearMap.id
  have h : Function.LeftInverse T D := ht
  exact h.rightInverse_of_surjective (LinearMap.surjective_of_injective h.injective) x

omit [FiniteDimensional ℝ E] in
theorem shifted_coercivity {C : E →ₗ[ℝ] E} {δ : ℝ} (hd : 0 < δ)
    (hp : ∀ v, 0 ≤ ⟪C v,v⟫) (x : E) : ‖x‖ ≤ ‖C x + δ • x‖ / δ := by
  rw [le_div_iff₀ hd]
  by_cases hx : x = 0
  · simp [hx]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  refine le_trans ?_ (real_inner_le_norm (C x + δ • x) x)
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  linarith only [hp x]

end P21481
