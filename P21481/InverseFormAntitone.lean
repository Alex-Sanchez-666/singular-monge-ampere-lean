import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem inverse_form_antitone (C D L T : E →ₗ[ℝ] E)
    (hs : C.IsSymmetric) (hp : ∀ x, 0 ≤ ⟪C x,x⟫)
    (hl : ∀ x, L (C x) = x) (ht : ∀ x, T (D x) = x)
    (hcd : ∀ x, ⟪C x,x⟫ ≤ ⟪D x,x⟫) (v : E) :
    ⟪v,T v⟫ ≤ ⟪v,L v⟫ := by
  have hc : Function.LeftInverse L C := hl
  have hd : Function.LeftInverse T D := ht
  have h1 := hc.rightInverse_of_surjective
    (LinearMap.surjective_of_injective hc.injective)
  have h2 := hd.rightInverse_of_surjective
    (LinearMap.surjective_of_injective hd.injective)
  have he : ⟪C (T v),L v⟫ = ⟪v,T v⟫ := by
    rw [hs,h1 v,real_inner_comm]
  have hn := hp (L v - T v)
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,h1 v,he] at hn
  have hu := hcd (T v)
  rw [h2 v] at hu
  linarith

theorem inverse_trace_antitone (J L T : E →ₗ[ℝ] E)
    (h : ∀ v, ⟪v,T v⟫ ≤ ⟪v,L v⟫) :
    LinearMap.trace ℝ E (J.comp (T.comp (LinearMap.adjoint J))) ≤
      LinearMap.trace ℝ E (J.comp (L.comp (LinearMap.adjoint J))) := by
  let e := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ e,LinearMap.trace_eq_sum_inner _ e]
  apply Finset.sum_le_sum
  intro i _
  simp only [LinearMap.comp_apply]
  rw [← LinearMap.adjoint_inner_left J,← LinearMap.adjoint_inner_left J]
  exact h _

end P21481
