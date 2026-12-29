import P21481.AxisStretch
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e y : E} {W : Set V}

noncomputable def orthogonalBlocks (V : Submodule ℝ E) (T : V →ₗ[ℝ] V)
    (U : Vᗮ →ₗ[ℝ] Vᗮ) : E →ₗ[ℝ] E :=
  V.subtype ∘ₗ T ∘ₗ V.orthogonalProjectionOnto.toLinearMap +
  Vᗮ.subtype ∘ₗ U ∘ₗ Vᗮ.orthogonalProjectionOnto.toLinearMap

theorem orthogonalBlocks_det (V : Submodule ℝ E) (T : V →ₗ[ℝ] V)
    (U : Vᗮ →ₗ[ℝ] Vᗮ) :
    (orthogonalBlocks V T U).det = T.det * U.det := by
  let F := V.prodEquivOfIsCompl _ V.isCompl_orthogonal
  have h : orthogonalBlocks V T U = F.toLinearMap ∘ₗ T.prodMap U ∘ₗ F.symm.toLinearMap := by
    ext v
    obtain ⟨⟨p,q⟩,rfl⟩ := F.surjective v
    rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    change (T (V.orthogonalProjectionOnto ((p:E)+(q:E))) : E) +
      (U (Vᗮ.orthogonalProjectionOnto ((p:E)+(q:E))) : E) = (T p:E) + (U q:E)
    rw [map_add,map_add Vᗮ.orthogonalProjectionOnto,V.orthogonalProjectionOnto_mem_subspace_eq_self,
      V.orthogonalProjectionOnto_apply_of_mem_orthogonal q.property,
      Vᗮ.orthogonalProjectionOnto_mem_subspace_eq_self,
      Vᗮ.orthogonalProjectionOnto_apply_of_mem_orthogonal (show (p:E) ∈ Vᗮᗮ by simp),
      add_zero,zero_add]
  rw [h,LinearMap.det_conj,LinearMap.det_prodMap]

theorem orthogonalBlocks_pair (V : Submodule ℝ E) (T : V →ₗ[ℝ] V)
    (U : Vᗮ →ₗ[ℝ] Vᗮ) (x y : E) :
    ⟪orthogonalBlocks V T U x,y⟫ =
      ⟪T (V.orthogonalProjectionOnto x),V.orthogonalProjectionOnto y⟫ +
      ⟪U (Vᗮ.orthogonalProjectionOnto x),Vᗮ.orthogonalProjectionOnto y⟫ := by
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact inner_add_left _ _ _
end P21481
