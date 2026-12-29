import P21481.AxisProduct
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e y : E} {W : Set V}

noncomputable def formPull (S B : E →ₗ[ℝ] E) : E →ₗ[ℝ] E :=
  S.adjoint ∘ₗ B ∘ₗ S

theorem formPull_pair (S B : E →ₗ[ℝ] E) (x y : E) :
    ⟪formPull S B x,y⟫ = ⟪B (S x),S y⟫ := by
  rw [formPull,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.adjoint_inner_left]

theorem formPull_det {S : E →ₗ[ℝ] E} (hs : S.det = 1) (B : E →ₗ[ℝ] E) :
    (formPull S B).det = B.det := by
  let b := stdOrthonormalBasis ℝ E
  have ha : LinearMap.det S.adjoint = LinearMap.det S := by
    rw [← LinearMap.det_toMatrix b.toBasis,LinearMap.toMatrix_adjoint b b,
      Matrix.det_conjTranspose,LinearMap.det_toMatrix]
    simp
  rw [formPull,LinearMap.det_comp,LinearMap.det_comp,ha,hs,one_mul,mul_one]
end P21481
