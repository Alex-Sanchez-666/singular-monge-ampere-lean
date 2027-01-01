import P21481.RestrictedAxes
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {d : ℕ}

variable [FiniteDimensional ℝ E] {L M : E ≃ₗ[ℝ] E}

theorem nested_adjoint_bound {a b : E} {R : ℝ} (hr : 0 ≤ R)
    (h : ∀ y ∈ closedBall a 1, M.symm (L y) ∈ closedBall b R) (x : E) :
    ‖LinearMap.adjoint L.toLinearMap x‖ ≤ R * ‖LinearMap.adjoint M.toLinearMap x‖ := by
  let z := LinearMap.adjoint L.toLinearMap x
  by_cases hz : z = 0
  · change ‖z‖ ≤ _
    rw [hz,norm_zero]
    exact mul_nonneg hr (norm_nonneg _)
  let e := ‖z‖⁻¹ • z
  have he : ‖e‖ = 1 := norm_smul_inv_norm hz
  let y := M.symm (L (a+e))
  let w := M.symm (L (a-e))
  have hy : dist y b ≤ R := mem_closedBall.mp (h _ (by simp [mem_closedBall,dist_eq_norm,he]))
  have hw : dist w b ≤ R := mem_closedBall.mp (h _ (by simp [mem_closedBall,dist_eq_norm,sub_eq_add_neg,he]))
  have hd : ‖y-w‖ ≤ 2*R := by rw [← dist_eq_norm]; linarith [dist_triangle_right y w b]
  have hm : M (y-w) = L ((2:ℝ) • e) := by
    unfold y w
    rw [map_sub,M.apply_symm_apply,M.apply_symm_apply,← map_sub,two_smul]
    congr 1
    abel
  have hi := (real_inner_le_norm (y-w) (LinearMap.adjoint M.toLinearMap x)).trans
    (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  rw [LinearMap.adjoint_inner_right] at hi
  change ⟪M (y-w),x⟫ ≤ _ at hi
  rw [hm] at hi
  change ⟪L.toLinearMap ((2:ℝ) • e),x⟫ ≤ _ at hi
  rw [← LinearMap.adjoint_inner_right,real_inner_smul_left] at hi
  have hez : ⟪e,z⟫ = ‖z‖ := by
    unfold e
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,pow_two,← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz),one_mul]
  change 2 * ⟪e,z⟫ ≤ _ at hi
  rw [hez] at hi
  change ‖z‖ ≤ _
  linarith

end P21481
