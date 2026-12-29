import P21481.StripMap
import P21481.CapUpdate
import P21481.StripSlab
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d k : ℕ}
variable {v : OrthonormalBasis (Fin d) ℝ E} {K : Set E} {M : ℝ} (s : StripData v k M K)
variable [FiniteDimensional ℝ E]

theorem strip_transform (hk : 0 < k) (hkd : k < d)
    (hi : closedBall (0:E) 1 ⊆ K) {R C J : ℝ} (hR : 0 < R)
    (hC : 0 < C) (hM : 0 < M) (hJ : 0 < J)
    (hb : ∀ x ∈ K, ‖x‖ ≤ C*R) {e : E} (he : ‖e‖ = 1)
    (hl : ∀ i : Fin d, k ≤ i.val → ⟪v i,e⟫ = 0)
    (hp : s.p = ‖s.p‖ • e) :
    ∃ S : E ≃ₗ[ℝ] E, R⁻¹^(k-1)/2 ≤ volumeFactor S ∧
      ∀ x ∈ K, |⟪x,e⟫| ≤ J →
        ‖S.toLinearMap.adjoint x‖ ≤ d*(C+M+M*J+J) := by
  let f := (innerSL ℝ e).toLinearMap
  have hf : 1/2 ≤ f e := by
    change 1/2 ≤ ⟪e,e⟫
    rw [real_inner_self_eq_norm_sq,he]
    norm_num
  obtain ⟨S,hS,H⟩ := cap_update _ (inv_pos.mpr hR) hk (stripMap_det s hkd R⁻¹)
    (stripMap_long s R⁻¹ hl) f hf (show |(1:ℝ)|=1 by simp)
  refine ⟨S,hS,?_⟩
  intro x hx hxe
  have h1 : |⟪x,s.p⟫| ≤ M*J := by
    conv_lhs => rw [hp,real_inner_smul_right,abs_mul,abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul (strip_support_norm s hi) hxe (abs_nonneg _) hM.le
  have h2 (i : Fin d) : |⟪stripMap s R⁻¹ (v i),x⟫| ≤ C+M+M*J := by
    rw [stripMap_axis]
    split
    · rw [real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr hR)]
      have h : |⟪v i,x⟫| ≤ C*R := (abs_real_inner_le_norm _ _).trans
        (by rw [v.norm_eq_one,one_mul]; exact hb x hx)
      apply (mul_le_mul_of_nonneg_left h (inv_pos.mpr hR).le).trans
      rw [mul_comm C R,inv_mul_cancel_left₀ hR.ne']
      nlinarith
    rw [real_inner_comm]
    exact (s.width x hx i (by omega)).trans (by linarith [(abs_le.mp h1).1])
  have h3 (i : Fin d) : |⟪v i,S.toLinearMap.adjoint x⟫| ≤ C+M+M*J+J := by
    rw [LinearMap.adjoint_inner_right]
    change |⟪S (v i),x⟫| ≤ _
    rw [H,one_smul,inner_add_left,real_inner_smul_left]
    apply (abs_add_le _ _).trans
    apply add_le_add (h2 i)
    change |⟪e,v i⟫ * ⟪e,x⟫| ≤ J
    rw [abs_mul,real_inner_comm x e]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
      (by rw [he,v.norm_eq_one,one_mul]))).trans hxe
  conv_lhs => rw [← v.sum_repr' (S.toLinearMap.adjoint x)]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin d, (C+M+M*J+J) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,v.norm_eq_one,mul_one,Real.norm_eq_abs]
      exact h3 i
    _ = _ := by simp [mul_add]
end P21481
