import P21481.WeightedVarianceBound
import P21481.ClipCenter
import P21481.PositionFatou
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem positive_form_inverse (C : E →ₗ[ℝ] E)
    (hp : ∀ x ≠ 0, 0 < ⟪C x,x⟫) :
    ∃ T : E →ₗ[ℝ] E, ∀ x, T (C x) = x := by
  have hi : Function.Injective C := by
    intro x y h
    by_contra hn
    have hf := hp (x-y) (sub_ne_zero.mpr hn)
    simp [map_sub,h] at hf
  let e := LinearEquiv.ofBijective C ⟨hi,LinearMap.surjective_of_injective hi⟩
  exact ⟨e.symm.toLinearMap,fun x => e.symm_apply_apply x⟩

end P21481
