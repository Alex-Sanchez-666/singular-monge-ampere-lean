import Mathlib.LinearAlgebra.Matrix.Block
import P21481.ShortSpace
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {d k : ℕ}

theorem shear_det (v : OrthonormalBasis (Fin d) ℝ E) (hk : k < d)
    (A : E →ₗ[ℝ] E) (hl : ∀ j : Fin d, j.val < k → A (v j) = 0)
    (hs : ∀ i : Fin d, k ≤ i.val → ∀ x, ⟪v i,A x⟫ = -⟪v i,x⟫) (l : ℝ) :
    LinearMap.det (LinearMap.id + (1-l) • A) = l^(d-k) := by
  let B := LinearMap.id + (1-l) • A
  let P := LinearMap.toMatrix v.toBasis v.toBasis B
  have hp (i j : Fin d) : P i j = ⟪v i,v j⟫ + (1-l)*⟪v i,A (v j)⟫ := by
    unfold P B
    rw [LinearMap.toMatrix_apply,v.coe_toBasis_repr_apply,v.repr_apply_apply,
      v.coe_toBasis,LinearMap.add_apply,LinearMap.id_apply,LinearMap.smul_apply,
      inner_add_right,real_inner_smul_right]
  have ht : P.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    rw [hp]
    have h0 : ⟪v i,v j⟫ = 0 := v.orthonormal.2 hij.ne'
    by_cases hj : j.val < k
    · simp [hl j hj,h0]
    rw [hs i (by omega),h0]
    ring
  let a : Fin d := ⟨k,hk⟩
  have he (i : Fin d) : P i i = if i ∈ Finset.Ici a then l else 1 := by
    rw [hp]
    have h1 : ⟪v i,v i⟫ = 1 := by simp
    split_ifs with h
    · rw [hs i (show a ≤ i from Finset.mem_Ici.mp h),h1]
      ring
    have hi : i.val < k := lt_of_not_ge (fun h' => h (Finset.mem_Ici.mpr h'))
    rw [hl i hi,inner_zero_right,h1,mul_zero,add_zero]
  rw [← LinearMap.det_toMatrix v.toBasis,Matrix.det_of_isUpperTriangular ht]
  change (∏ i, P i i) = _
  simp_rw [he]
  rw [Fintype.prod_ite_mem,Finset.prod_const,Fin.card_Ici]
end P21481
