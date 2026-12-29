import P21481.VolumeFactor
import Mathlib.Analysis.InnerProductSpace.Adjoint
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem paired_coordinates (L : E ≃ₗ[ℝ] E) {t l : ℝ} (ht : 0 < t) (hl : 0 < l) :
    ∃ T B : E ≃ₗ[ℝ] E, (∀ x y : E, ⟪L y,T x⟫ = t * ⟪y,x⟫) ∧
      (∀ x : E, B (T x) = (t/l) • x) ∧
      (∀ x : E, B x = l⁻¹ • LinearMap.adjoint L.toLinearMap x) := by
  let A := LinearMap.adjoint L.toLinearMap
  have hi : Function.Injective A := by
    intro x y he
    apply ext_inner_left ℝ
    intro z
    obtain ⟨w,rfl⟩ := L.surjective z
    change ⟪L.toLinearMap w,x⟫ = ⟪L.toLinearMap w,y⟫
    rw [← LinearMap.adjoint_inner_right,← LinearMap.adjoint_inner_right]
    exact congrArg (fun v => ⟪w,v⟫) he
  let F := LinearEquiv.ofBijective A ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  let T := F.symm.trans (LinearEquiv.smulOfNeZero ℝ E t ht.ne')
  let B := F.trans (LinearEquiv.smulOfNeZero ℝ E l⁻¹ (inv_ne_zero hl.ne'))
  refine ⟨T,B,?_,?_,fun _ => rfl⟩
  · intro x y
    change ⟪L.toLinearMap y,t • F.symm x⟫ = _
    rw [real_inner_smul_right,← LinearMap.adjoint_inner_right]
    change t * ⟪y,F (F.symm x)⟫ = _
    rw [F.apply_symm_apply]
  intro x
  change l⁻¹ • F (t • F.symm x) = _
  rw [map_smul,F.apply_symm_apply,smul_smul,div_eq_inv_mul]
end P21481
