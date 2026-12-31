import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import P21481.ConeWeightContraction
import P21481.HemisphereReflectionGap
import P21481.ShearComparison
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped ENNReal
open scoped InnerProductSpace

omit [FiniteDimensional ℝ E] in
theorem normal_reflection {e : E} (he : ‖e‖ = 1) :
    ∃ S : E ≃ₗᵢ[ℝ] E, ∀ x, S x = x - (2*⟪e,x⟫) • e := by
  refine ⟨(ℝ ∙ e)ᗮ.reflection,fun x => ?_⟩
  rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply]
  simp [he,two_smul,mul_smul,neg_sub]

omit [FiniteDimensional ℝ E] in
theorem reflected_support {F : E → ℝ} {S : E ≃ₗᵢ[ℝ] E} {e : E}
    (hS : ∀ x, S x = x - (2*⟪e,x⟫) • e) {δ : ℝ} (hδ : 0 < δ) (c M : ℝ)
    {x p : E} (hp : p ∈ slopes univ F (S x)) :
    (1+δ) • S p + c • e ∈ slopes univ
      (fun z => (1+δ)*F (S z) + c*⟪e,z⟫ - δ*M) x := by
  intro z _
  have hs := hp (S z) (mem_univ _)
  rw [← map_sub,hS (z-x),inner_sub_right,real_inner_smul_right,real_inner_comm e p] at hs
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,hS p,
    inner_sub_left,real_inner_smul_left,inner_sub_right e]
  simp only [inner_sub_right] at hs ⊢
  linarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ 1+δ by positivity)]

end P21481
