import P21481.PrincipalFrame
open Metric Set
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem symmetric_normalization (L : E ≃ₗ[ℝ] E) {K : Set E} {a : E} {r : ℝ}
    (hi : closedBall a 1 ⊆ L ⁻¹' K) (ho : L ⁻¹' K ⊆ closedBall (0:E) r) :
    ∃ (M : E ≃ₗ[ℝ] E) (b : E), LinearMap.adjoint M.toLinearMap = M.toLinearMap ∧
      closedBall b 1 ⊆ M ⁻¹' K ∧ M ⁻¹' K ⊆ closedBall (0:E) r := by
  let p := Classical.choice (principal_frame_exists L rfl)
  let R := p.w.equiv p.v (Equiv.refl _)
  let M := R.toLinearEquiv.trans L
  refine ⟨M,R.symm a,?_,?_,?_⟩
  · apply p.w.toBasis.ext
    intro i
    have he : R (p.w i) = p.v i := by simp [R]
    apply ext_inner_left ℝ
    intro y
    rw [LinearMap.adjoint_inner_right]
    change ⟪L.toLinearMap (R y),p.w i⟫ = ⟪y,L (R (p.w i))⟫
    rw [← LinearMap.adjoint_inner_right,p.backward,he,p.forward,
      real_inner_smul_right,real_inner_smul_right,← he,R.inner_map_map]
  · intro x hx
    change R x ∈ L ⁻¹' K
    apply hi
    rw [mem_closedBall,← R.apply_symm_apply a,R.isometry.dist_eq]
    exact hx
  · intro x hx
    have h : R x ∈ closedBall (0:E) r := ho hx
    simpa only [mem_closedBall,dist_zero_right,R.norm_map] using h

end P21481
