import P21481.RestrictedAxes
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {d : ℕ}

variable [FiniteDimensional ℝ E] {L M : E ≃ₗ[ℝ] E}

theorem axes_of_adjoint_bound (p : PrincipalFrame L d) (q : PrincipalFrame M d)
    (j : Fin d) {x : E} (hx : x ≠ 0) (hl : ∀ i, j < i → ⟪p.w i,x⟫ = 0)
    (hs : x ∈ shortSpace q.w j.val) {R : ℝ} (hr : 0 ≤ R)
    (hb : ‖LinearMap.adjoint L.toLinearMap x‖ ≤ R * ‖LinearMap.adjoint M.toLinearMap x‖) :
    p.l j ≤ R * q.l j := by
  have hlo : p.l j * ‖x‖ ≤ ‖LinearMap.adjoint L.toLinearMap x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [axis_norm_sq (v:=p.w) (w:=p.v) (l:=p.l) p.backward,mul_pow,
      ← p.w.sum_sq_inner_right,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rcases le_or_gt i j with hi|hi
    · rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (p.pos j).le (p.order hi) 2) (sq_nonneg _)
    simp [hl i hi]
  have hu : ‖LinearMap.adjoint M.toLinearMap x‖ ≤ q.l j * ‖x‖ := by
    apply axis_restricted_le (v:=q.w) (w:=q.v) (l:=q.l) q.backward (q.pos j).le
    intro i
    rcases lt_or_ge i j with hi|hi
    · exact Or.inl (hs i hi)
    exact Or.inr (by rw [abs_of_pos (q.pos i)]; exact q.order hi)
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  rw [mul_assoc]
  exact hlo.trans (hb.trans (mul_le_mul_of_nonneg_left hu hr))

end P21481
