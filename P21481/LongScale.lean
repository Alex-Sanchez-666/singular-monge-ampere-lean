import P21481.ShearDet
import P21481.AxisNorm
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d k : ℕ}

noncomputable def longScale (v : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) (a : ℝ) :
    E →ₗ[ℝ] E :=
  v.toBasis.constr ℝ (fun i => (if i.val < k then a else 1) • v i)

theorem longScale_axis (v : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) (a : ℝ) (i : Fin d) :
    longScale v k a (v i) = (if i.val < k then a else 1) • v i := by
  unfold longScale
  exact v.toBasis.constr_basis ℝ _ i

theorem longScale_det (v : OrthonormalBasis (Fin d) ℝ E) (hk : k < d) (a : ℝ) :
    LinearMap.det (longScale v k a) = a^k := by
  let P := LinearMap.toMatrix v.toBasis v.toBasis (longScale v k a)
  have hp (i j : Fin d) : P i j = (if j.val < k then a else 1) * ⟪v i,v j⟫ := by
    unfold P
    rw [LinearMap.toMatrix_apply,v.coe_toBasis_repr_apply,v.repr_apply_apply,
      v.coe_toBasis,longScale_axis,real_inner_smul_right]
  have ht : P.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    rw [hp,v.orthonormal.2 hij.ne',mul_zero]
  let z : Fin d := ⟨k,hk⟩
  have he (i : Fin d) : P i i = if i ∈ Finset.Iio z then a else 1 := by
    simp only [hp,Finset.mem_Iio,real_inner_self_eq_norm_sq,v.norm_eq_one,one_pow,mul_one]
    change _ = if i.val < k then a else 1
    rfl
  rw [← LinearMap.det_toMatrix v.toBasis,Matrix.det_of_isUpperTriangular ht]
  change (∏ i, P i i) = _
  simp_rw [he]
  rw [Fintype.prod_ite_mem,Finset.prod_const,Fin.card_Iio]
end P21481
