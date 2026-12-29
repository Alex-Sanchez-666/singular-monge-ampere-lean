import P21481.ShortSpace
import P21481.AxisNorm
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {d : ℕ}

theorem axis_restricted_le {v w : OrthonormalBasis (Fin d) ℝ E} {l : Fin d → ℝ}
    {A : E →ₗ[ℝ] E} (h : ∀ i, A (v i) = l i • w i) {M : ℝ} (hM : 0 ≤ M)
    {x : E} (hl : ∀ i, ⟪v i,x⟫ = 0 ∨ |l i| ≤ M) : ‖A x‖ ≤ M * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [axis_norm_sq h,mul_pow,← v.sum_sq_inner_right,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rcases hl i with hi|hi
  · simp [hi]
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hi.trans (le_abs_self M))) (sq_nonneg _)

variable [FiniteDimensional ℝ E] {L T : E ≃ₗ[ℝ] E} (p : PrincipalFrame L d)
  {t : ℝ} (ht : 0 < t) (hp : ∀ x y : E, ⟪L y,T x⟫ = t*⟪y,x⟫)

include hp in
theorem short_test_bound (j : Fin d) {e : E} (he : e ∈ shortSpace p.v j.val)
    (hu : ‖e‖ = 1) (x : E) : t*⟪e,x⟫ ≤ p.l j * ‖T x‖ := by
  rw [← hp]
  apply (real_inner_le_norm _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h : ∀ i, ⟪p.v i,e⟫ = 0 ∨ |p.l i| ≤ p.l j := by
    intro i
    rcases lt_or_ge i j with hi|hi
    · exact Or.inl (he i hi)
    exact Or.inr (by rw [abs_of_pos (p.pos i)]; exact p.order hi)
  have hb := axis_restricted_le (A:=L.toLinearMap) (v:=p.v) (w:=p.w) (l:=p.l)
    p.forward (p.pos j).le h
  rw [hu,mul_one] at hb
  exact hb

include hp ht in
theorem long_rank_bound (i : Fin d) {x : E}
    (hx : ∀ j : Fin d, i < j → ⟪p.v j,x⟫ = 0) : ‖T x‖ ≤ (t/p.l i)*‖x‖ := by
  apply axis_restricted_le (A:=T.toLinearMap) (v:=p.v) (w:=p.w) (l:=fun j => t/p.l j)
    (axis_rank p hp) (div_pos ht (p.pos i)).le
  intro j
  rcases lt_or_ge i j with hj|hj
  · exact Or.inl (hx j hj)
  right
  rw [abs_of_pos (div_pos ht (p.pos j))]
  exact div_le_div_of_nonneg_left ht.le (p.pos i) (p.order hj)
end P21481
