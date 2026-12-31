import P21481.PositiveRankDecomposition
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem spectral_form_lower {A : E →ₗ[ℝ] E} (hs : A.IsSymmetric)
    {a : ℝ} (h : ∀ i, a ≤ hs.eigenvalues rfl i) (v : E) :
    a*‖v‖^2 ≤ ⟪A v,v⟫ := by
  let b := hs.eigenvectorBasis rfl
  have he (i) : A (b i) = (hs.eigenvalues rfl i : ℝ) • b i := hs.apply_eigenvectorBasis rfl i
  rw [← real_inner_self_eq_norm_sq]
  have hv := congrArg (fun w => ⟪w,v⟫) (b.sum_repr v)
  have hw := congrArg (fun w => ⟪A w,v⟫) (b.sum_repr v)
  dsimp only at hv hw
  rw [← hv,← hw]
  rw [map_sum,sum_inner,sum_inner,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [map_smul,he,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,
    OrthonormalBasis.repr_apply_apply]
  nlinarith [mul_le_mul_of_nonneg_right (h i) (sq_nonneg ⟪b i,v⟫)]

end P21481
