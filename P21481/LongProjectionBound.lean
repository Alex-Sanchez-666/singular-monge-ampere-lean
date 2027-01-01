import P21481.SectionAxisDecay
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {d : ℕ} {L : E ≃ₗ[ℝ] E}

noncomputable def longPlane (v : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) :=
  (shortSpace v k)ᗮ

theorem long_projection_bound (p : PrincipalFrame L d) (k : Fin d)
    {m : ℝ} (hm : 0 < m) (hl : ∀ i < k, m ≤ p.l i) (x : E) :
    m * ‖(longPlane p.w k.val).starProjection x‖ ≤ ‖LinearMap.adjoint L.toLinearMap x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [axis_norm_sq (v:=p.w) (w:=p.v) (l:=p.l) p.backward,mul_pow,
    ← p.w.sum_sq_inner_right,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rcases lt_or_ge i k with hi|hi
  · have hs := (shortSpace p.w k.val).starProjection_apply_mem x
    rw [longPlane,Submodule.starProjection_orthogonal_val,inner_sub_right,hs i hi,sub_zero,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le (hl i hi) 2) (sq_nonneg _)
  have hz := Submodule.inner_right_of_mem_orthogonal (short_axis_mem p.w hi)
    ((longPlane p.w k.val).starProjection_apply_mem x)
  rw [hz]
  simp [sq_nonneg]

end P21481
