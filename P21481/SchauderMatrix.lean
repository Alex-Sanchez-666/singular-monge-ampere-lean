import P21481.SchauderKernelReduction
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

noncomputable def schRank (v w : E) := (innerSL ℝ v).smulRight w

omit [FiniteDimensional ℝ E] in
theorem schRank_apply (v w x : E) : schRank v w x = ⟪v,x⟫ • w := rfl

omit [FiniteDimensional ℝ E] in
theorem schRank_norm (v w : E) : ‖schRank v w‖ ≤ ‖v‖ * ‖w‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [schRank_apply,norm_smul,mul_right_comm ‖v‖]
  exact mul_le_mul_of_nonneg_right (norm_inner_le_norm v x) (norm_nonneg _)

variable (L : (E →L[ℝ] E) →L[ℝ] ℝ)

noncomputable def schRow (v : E) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) {
    toFun := fun w => (L (schRank v w) + L (schRank w v)) / 2
    map_add' := by
      intro w z
      rw [show schRank v (w+z) = schRank v w + schRank v z by
            ext x; simp only [schRank_apply,add_apply,smul_add],
          show schRank (w+z) v = schRank w v + schRank z v by
            ext x; simp only [schRank_apply,add_apply,inner_add_left,add_smul],
          map_add,map_add]
      ring
    map_smul' := by
      intro t w
      rw [show schRank v (t • w) = t • schRank v w by
            ext x; simp only [schRank_apply,smul_apply,smul_comm t],
          show schRank (t • w) v = t • schRank w v by
            ext x; simp only [schRank_apply,smul_apply,real_inner_smul_left,mul_smul],
          map_smul,map_smul,RingHom.id_apply]
      simp only [smul_eq_mul]
      ring }

theorem schRow_apply (v w : E) :
    schRow L v w = (L (schRank v w) + L (schRank w v)) / 2 := rfl

theorem schRow_symm (v w : E) : schRow L v w = schRow L w v := by
  rw [schRow_apply,schRow_apply,add_comm]

/-- Symmetrize only the restriction to rank-one tensors. -/
noncomputable def schMatrix : E →L[ℝ] E :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) {
      toFun := schRow L
      map_add' := by
        intro v w
        ext z
        rw [add_apply,schRow_symm L _ z,map_add,schRow_symm L v z,
          schRow_symm L w z]
      map_smul' := by
        intro t v
        ext z
        rw [smul_apply,schRow_symm L _ z,map_smul,schRow_symm L v z,
          RingHom.id_apply] })

theorem schMatrix_inner (v w : E) : ⟪schMatrix L v,w⟫ =
    (L (schRank v w) + L (schRank w v)) / 2 := by
  change ⟪(InnerProductSpace.toDual ℝ E).symm (schRow L v),w⟫ = _
  rw [InnerProductSpace.toDual_symm_apply,schRow_apply]

theorem schMatrix_symm (v w : E) : ⟪schMatrix L v,w⟫ = ⟪v,schMatrix L w⟫ := by
  rw [real_inner_comm (schMatrix L w) v,schMatrix_inner,schMatrix_inner,add_comm]

theorem schMatrix_diag (v : E) : ⟪schMatrix L v,v⟫ = L (schRank v v) := by
  rw [schMatrix_inner]; ring

end P21481
