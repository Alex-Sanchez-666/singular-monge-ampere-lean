import P21481.SectionPlaneLimit
import P21481.ConvexSupport
import P21481.SectionAxisDecay
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem projected_ball_lift (V W : Submodule ℝ E) {K : Set E}
    {r D δ : ℝ} (hr : 0 ≤ r) (hd : ∀ x ∈ K, ‖x‖ ≤ D)
    (hb : closedBall (0:V) r ⊆ V.orthogonalProjectionOnto '' K)
    (hp : dist V.starProjection W.starProjection ≤ δ)
    (z : E) (hz : z ∈ W) (hu : ‖z‖ = 1) :
    ∃ x ∈ K, r - δ*(D+r) ≤ ⟪x,z⟫ := by
  let y := r • z
  have hy : ‖y‖ = r := by simp [y,norm_smul,Real.norm_of_nonneg hr,hu]
  obtain ⟨x,hx,he⟩ := hb (show V.orthogonalProjectionOnto y ∈ closedBall (0:V) r from
    mem_closedBall_zero_iff.mpr ((V.norm_starProjection_apply_le y).trans hy.le))
  have hv : V.starProjection (y-x) = 0 := by
    rw [map_sub,V.starProjection_apply,V.starProjection_apply,he,sub_self]
  have ht := (V.starProjection - W.starProjection).le_opNorm (y-x)
  change ‖V.starProjection (y-x) - W.starProjection (y-x)‖ ≤ _ at ht
  rw [hv,zero_sub,norm_neg] at ht
  rw [dist_eq_norm] at hp
  have hh : ‖W.starProjection (y-x)‖ ≤ δ*(D+r) := by
    refine ht.trans (mul_le_mul hp ?_ (norm_nonneg _) ((norm_nonneg _).trans hp))
    exact (norm_sub_le _ _).trans (by linarith [hd x hx])
  have hi := real_inner_le_norm (W.starProjection (y-x)) z
  rw [W.inner_starProjection_left_eq_right,W.starProjection_eq_self_iff.mpr hz,
    inner_sub_left,hu,mul_one] at hi
  have hy' : ⟪y,z⟫ = r := by rw [show y = r • z from rfl,real_inner_smul_left,
    real_inner_self_eq_norm_sq,hu,one_pow,mul_one]
  exact ⟨x,hx,by linarith⟩

end P21481
