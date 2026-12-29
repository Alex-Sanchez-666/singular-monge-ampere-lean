import P21481.LongScale
import P21481.PrincipalFrame
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d k : ℕ}

theorem longScale_long (v : OrthonormalBasis (Fin d) ℝ E) (k : ℕ) (a : ℝ)
    {e : E} (he : ∀ i : Fin d, k ≤ i.val → ⟪v i,e⟫ = 0) :
    longScale v k a e = a • e := by
  conv_lhs => rw [← v.sum_repr' e]
  conv_rhs => rw [← v.sum_repr' e]
  rw [map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,longScale_axis]
  split
  · rw [smul_comm]
  simp [he i (by omega)]

theorem longScale_small (v : OrthonormalBasis (Fin d) ℝ E) {a : ℝ} (ha : 0 < a)
    {x : E} (hx : ‖x‖ ≤ 1) (hs : ∀ i : Fin d, k ≤ i.val → |⟪v i,x⟫| ≤ a) :
    ‖longScale v k a x‖ ≤ d*a := by
  conv_lhs => rw [← v.sum_repr' x]
  rw [map_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin d, a := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul,longScale_axis,norm_smul,norm_smul,v.norm_eq_one,mul_one,Real.norm_eq_abs]
      split
      · rw [Real.norm_of_nonneg ha.le]
        exact mul_le_of_le_one_left ha.le ((abs_real_inner_le_norm _ _).trans
          (by rw [v.norm_eq_one,one_mul]; exact hx))
      rw [norm_one,mul_one]
      exact hs i (by omega)
    _ = _ := by simp

theorem longScale_rank [FiniteDimensional ℝ E] {L T : E ≃ₗ[ℝ] E} (p : PrincipalFrame L d)
    {t : ℝ} (hp : ∀ x y : E, ⟪L y,T x⟫ = t*⟪y,x⟫)
    (k : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (x : E) :
    ‖T (longScale p.v k a x)‖ ≤ ‖T x‖ := by
  have H := axis_norm_sq (A:=T.toLinearMap) (v:=p.v) (w:=p.w)
    (l:=fun i => t/p.l i) (axis_rank p hp)
  have h := axis_component (A:=longScale p.v k a) (v:=p.v) (w:=p.v)
    (l:=fun i => if i.val < k then a else 1) (longScale_axis p.v k a)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change ‖T.toLinearMap (longScale p.v k a x)‖^2 ≤ ‖T.toLinearMap x‖^2
  rw [H,H]
  apply Finset.sum_le_sum
  intro i _
  rw [h]
  split
  · rw [mul_left_comm,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ha.le ha')
  rw [one_mul]
end P21481
