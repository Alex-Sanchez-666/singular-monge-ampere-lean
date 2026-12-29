import P21481.ShearCorrection
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {d : ℕ}

theorem correction_support (v : OrthonormalBasis (Fin d) ℝ E) (a : Fin d)
    (e : E) {b M : ℝ} (hm : 0 < M) {r s : Fin d → E} {x y : E}
    (hr : ∀ i ∈ Finset.Ici a, ⟪y,r i⟫ ≤ 2*M)
    (hs : ∀ i ∈ Finset.Ici a, ⟪y,s i⟫ ≤ 2*M)
    (hx : ‖x‖ ≤ 4*b*⟪e,x⟫) :
    ⟪y,shearCorrection v a e b r s x⟫ ≤ (8*b*M*d)*⟪e,x⟫ := by
  rw [correction_apply,inner_sum]
  calc
    _ ≤ ∑ _i ∈ Finset.Ici a, (2*M)*(4*b*⟪e,x⟫) := by
      apply Finset.sum_le_sum
      intro i hi
      have hw : |⟪v i,x⟫| ≤ 4*b*⟪e,x⟫ := (abs_real_inner_le_norm (v i) x).trans (by rw [v.norm_eq_one,one_mul]; exact hx)
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
      linarith [mul_le_mul_of_nonneg_left (hr i hi)
        (show 0 ≤ (4*b*⟪e,x⟫ - ⟪v i,x⟫)/2 by linarith [(abs_le.mp hw).2]),
        mul_le_mul_of_nonneg_left (hs i hi)
        (show 0 ≤ (4*b*⟪e,x⟫ + ⟪v i,x⟫)/2 by linarith [(abs_le.mp hw).1])]
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Fin.card_Ici]
      have hd : ((d-a.val:ℕ):ℝ) ≤ d := by exact_mod_cast Nat.sub_le d a.val
      have ht := mul_le_mul_of_nonneg_right hd
        (mul_nonneg (show 0 ≤ 2*M by positivity) ((norm_nonneg x).trans hx))
      linarith
end P21481
