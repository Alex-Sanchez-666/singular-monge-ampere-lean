import P21481.SectionPlaneLimit
import P21481.ConvexSupport
import P21481.SectionAxisDecay
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem projected_ball_of_tests (W : Submodule ℝ E) {K : Set E} (hc : Convex ℝ K)
    (hk : IsCompact K) (hne : K.Nonempty) {r : ℝ}
    (ht : ∀ z ∈ W, ‖z‖ = 1 → ∃ x ∈ K, r ≤ ⟪x,z⟫) :
    closedBall (0:W) r ⊆ W.orthogonalProjectionOnto '' K := by
  intro y hy
  by_contra h
  let P := W.orthogonalProjectionOnto
  have hs : IsClosed (P '' K) := (hk.image P.continuous).isClosed
  obtain ⟨f,b,hf,hb⟩ := geometric_hahn_banach_closed_point (hc.linear_image P.toLinearMap) hs h
  let z := (InnerProductSpace.toDual ℝ W).symm f
  have he (q : W) : ⟪q,z⟫ = f q := by
    rw [real_inner_comm z q,InnerProductSpace.toDual_symm_apply]
  have hl (x) (hx : x ∈ K) : ⟪x,(z:E)⟫ < ⟪y,z⟫ := by
    rw [← W.inner_orthogonalProjectionOnto_eq_of_mem_right z x,he,he]
    exact (hf _ ⟨x,hx,rfl⟩).trans hb
  have hp : 0 < ‖(z:E)‖ := by
    obtain ⟨x,hx⟩ := hne
    have hne' : z ≠ 0 := by intro hz; have := hl x hx; simp [hz] at this
    exact norm_pos_iff.mpr (by exact_mod_cast hne')
  obtain ⟨x,hx,hx'⟩ := ht (‖(z:E)‖⁻¹ • (z:E)) (W.smul_mem _ z.property)
    (norm_smul_inv_norm (norm_pos_iff.mp hp))
  rw [real_inner_smul_right,← div_eq_inv_mul,le_div_iff₀ hp] at hx'
  exact (hl x hx).not_ge ((real_inner_le_norm y z).trans
    ((mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hy) (norm_nonneg z)).trans hx'))

end P21481
