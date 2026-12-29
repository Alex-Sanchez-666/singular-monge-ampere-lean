import Mathlib.Analysis.InnerProductSpace.Spectrum
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {A B : E →ₗ[ℝ] E}

theorem positive_rank_decomposition (h : A.IsSymmetric) (hp : ∀ v, 0 ≤ ⟪A v,v⟫) :
    ∃ (f : Fin (Module.finrank ℝ E) → E →ₗ[ℝ] ℝ) (x : Fin (Module.finrank ℝ E) → E),
      A = ∑ i, (f i).smulRight (x i) ∧ ∀ i v, 0 ≤ ⟪(f i).smulRight (x i) v,v⟫ := by
  let b := h.eigenvectorBasis rfl
  let f := fun i => (innerSL ℝ (b i)).toLinearMap
  refine ⟨f,fun i => A (b i),?_,?_⟩
  · ext v
    rw [LinearMap.sum_apply]
    have he := congrArg A (b.sum_repr v)
    simp only [map_sum,map_smul,OrthonormalBasis.repr_apply_apply] at he
    exact he.symm
  intro i v
  have he : A (b i) = (h.eigenvalues rfl i : ℝ) • b i := h.apply_eigenvectorBasis rfl i
  have hn := hp (b i)
  rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,b.orthonormal.1 i] at hn
  simp only [one_pow,mul_one] at hn
  simp only [LinearMap.smulRight_apply,he,real_inner_smul_left,real_inner_smul_left]
  change 0 ≤ ⟪b i,v⟫ * (h.eigenvalues rfl i * ⟪b i,v⟫)
  rw [mul_left_comm,← sq]
  exact mul_nonneg hn (sq_nonneg _)
end P21481
