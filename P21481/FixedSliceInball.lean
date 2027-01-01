import P21481.ConvexBallMix
import P21481.ShortSliceVolume
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem fixed_slice_inball (V : Submodule ℝ E) (L : E ≃ₗ[ℝ] E)
    {K : Set E} (hc : Convex ℝ K) (hk : IsCompact K) (hz : (0:E) ∈ K)
    {a : E} (hi : closedBall a 1 ⊆ L ⁻¹' K) {c : ℝ} (h : 0 < c)
    (hp : closedBall 0 (c*diam K) ⊆ V.orthogonalProjectionOnto '' K) :
    ∃ z : Vᗮ, closedBall (L.symm z) (c/(1+c)) ⊆ L ⁻¹' K := by
  have ha : L a ∈ K := hi (mem_closedBall_self zero_le_one)
  have hm : ‖L a‖ ≤ diam K := by simpa using dist_le_diam_of_mem hk.isBounded ha hz
  have hw : (-c) • V.orthogonalProjectionOnto (L a) ∈ V.orthogonalProjectionOnto '' K := by
    apply hp
    rw [mem_closedBall_zero_iff,norm_smul,norm_neg,Real.norm_of_nonneg h.le]
    exact mul_le_mul_of_nonneg_left ((V.norm_orthogonalProjectionOnto_apply_le _).trans hm) h.le
  obtain ⟨y,hy,he⟩ := hw
  let z := (c/(1+c)) • L a + (1/(1+c)) • y
  have hzero : V.orthogonalProjectionOnto z = 0 := by
    unfold z
    rw [map_add,map_smul,map_smul,he,smul_smul,← add_smul,
      show c/(1+c)+1/(1+c)* -c = 0 by rw [div_mul_eq_mul_div,← add_div,one_mul,add_neg_cancel,zero_div],
      zero_smul]
  have hmem := V.sub_starProjection_mem_orthogonal z
  have hpz : V.starProjection z = 0 := congrArg V.subtype hzero
  rw [hpz,sub_zero] at hmem
  refine ⟨⟨z,hmem⟩,?_⟩
  have hy' : L.symm y ∈ L ⁻¹' K := by rwa [mem_preimage,L.apply_symm_apply]
  have hb := convex_ball_mix (hc.linear_preimage L.toLinearMap) hi hy'
    (by positivity : 0 < c/(1+c)) (by positivity : 0 ≤ 1/(1+c))
    (by rw [← add_div,add_comm c,div_self (by positivity)])
  change closedBall (L.symm z) _ ⊆ _
  unfold z
  rw [map_add,map_smul,map_smul,L.symm_apply_apply]
  rwa [mul_one] at hb

end P21481
