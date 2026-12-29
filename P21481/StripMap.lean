import P21481.StripData
import P21481.LongScale
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d k : ℕ}
variable {v : OrthonormalBasis (Fin d) ℝ E} {K : Set E} {M : ℝ} (s : StripData v k M K)

noncomputable def stripMap (a : ℝ) : E →ₗ[ℝ] E :=
  v.toBasis.constr ℝ (fun i => if i.val < k then a • v i else s.r i)

theorem stripMap_axis (a : ℝ) (i : Fin d) :
    stripMap s a (v i) = if i.val < k then a • v i else s.r i := by
  unfold stripMap
  exact v.toBasis.constr_basis ℝ _ i

theorem stripMap_det (hk : k < d) (a : ℝ) :
    LinearMap.det (stripMap s a) = a^k := by
  let P := LinearMap.toMatrix v.toBasis v.toBasis (stripMap s a)
  have hp (i j : Fin d) : P i j = ⟪v i,if j.val < k then a • v j else s.r j⟫ := by
    unfold P
    rw [LinearMap.toMatrix_apply,v.coe_toBasis_repr_apply,v.repr_apply_apply,
      v.coe_toBasis,stripMap_axis]
  have ht : P.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    rw [hp]
    split
    · rw [real_inner_smul_right,v.orthonormal.2 hij.ne',mul_zero]
    rw [s.lift j (by omega) _ (short_axis_mem v (by omega)),v.orthonormal.2 hij.ne']
  let z : Fin d := ⟨k,hk⟩
  have he (i : Fin d) : P i i = if i ∈ Finset.Iio z then a else 1 := by
    simp only [hp,Finset.mem_Iio]
    change _ = if i.val < k then a else 1
    split
    · simp [real_inner_smul_right]
    rw [s.lift i (by omega) _ (short_axis_mem v (by omega))]
    simp
  rw [← LinearMap.det_toMatrix v.toBasis,Matrix.det_of_isUpperTriangular ht]
  change (∏ i, P i i) = _
  simp_rw [he]
  rw [Fintype.prod_ite_mem,Finset.prod_const,Fin.card_Iio]

theorem stripMap_long (a : ℝ) {e : E} (he : ∀ i : Fin d, k ≤ i.val → ⟪v i,e⟫ = 0) :
    stripMap s a e = a • e := by
  conv_lhs => rw [← v.sum_repr' e]
  conv_rhs => rw [← v.sum_repr' e]
  rw [map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,stripMap_axis]
  split
  · rw [smul_comm]
  simp [he i (by omega)]
end P21481
