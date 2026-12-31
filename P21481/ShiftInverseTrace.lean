import P21481.InverseFormAntitone
import P21481.PositiveFormInverse
import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem shift_inverse_trace (C L J : E →ₗ[ℝ] E) (hs : C.IsSymmetric)
    (hp : ∀ x, 0 ≤ ⟪C x,x⟫) (hl : ∀ x, L (C x) = x) {δ : ℝ} (hd : 0 < δ) :
    ∃ T : E →ₗ[ℝ] E, (∀ x, T (C x + δ • x) = x) ∧
      LinearMap.trace ℝ E (J.comp (T.comp (LinearMap.adjoint J))) ≤
        LinearMap.trace ℝ E (J.comp (L.comp (LinearMap.adjoint J))) := by
  let D : E →ₗ[ℝ] E := C + δ • LinearMap.id
  have he (x : E) : ⟪D x,x⟫ = ⟪C x,x⟫ + δ * ‖x‖^2 := by
    simp [D,inner_add_left,real_inner_smul_left]
  have hd' (x : E) (hx : x ≠ 0) : 0 < ⟪D x,x⟫ := by
    rw [he]
    exact add_pos_of_nonneg_of_pos (hp x) (mul_pos hd (pow_pos (norm_pos_iff.mpr hx) _))
  obtain ⟨T,ht⟩ := positive_form_inverse D hd'
  refine ⟨T,ht,inverse_trace_antitone J L T (inverse_form_antitone C D L T hs hp hl ht ?_)⟩
  intro x
  rw [he]
  exact le_add_of_nonneg_right (by positivity)

end P21481
