import P21481.RankDet
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d k : ℕ}
variable [FiniteDimensional ℝ E]

theorem cap_update (D : E →ₗ[ℝ] E) {a : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hd : LinearMap.det D = a^k) {e : E} (he : D e = a • e)
    (f : E →ₗ[ℝ] ℝ) (hf : 1/2 ≤ f e) {s : ℝ} (hs : |s| = 1) :
    ∃ S : E ≃ₗ[ℝ] E, a^(k-1)/2 ≤ volumeFactor S ∧
      ∀ x, S x = s • (D x + f x • e) := by
  let A := s • D.comp (LinearMap.id + f.smulRight (a⁻¹ • e))
  have hdet : a^(k-1)/2 ≤ |LinearMap.det A| := by
    unfold A
    rw [LinearMap.det_smul,LinearMap.det_comp,hd,det_rank_update,map_smul,smul_eq_mul,
      abs_mul,abs_pow,hs,one_pow,one_mul]
    apply le_trans _ (le_abs_self _)
    have hu : a^k = a^(k-1)*a := by rw [← pow_succ,Nat.sub_add_cancel hk]
    rw [hu,mul_assoc,show a*(1+a⁻¹*f e) = a+f e by field_simp]
    nlinarith [mul_le_mul_of_nonneg_left hf (show 0 ≤ a^(k-1) by positivity),
      show 0 < a^(k-1)*a by positivity]
  have hn := abs_pos.mp ((show 0 < a^(k-1)/2 by positivity).trans_le hdet)
  refine ⟨A.equivOfDetNeZero hn,hdet,?_⟩
  intro x
  change s • D (x + f x • (a⁻¹ • e)) = _
  rw [map_add,map_smul,map_smul,he,inv_smul_smul₀ ha.ne']
end P21481
