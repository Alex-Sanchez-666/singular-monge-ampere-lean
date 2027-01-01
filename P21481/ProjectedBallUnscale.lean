import P21481.SectionPlaneLimit
import P21481.ConvexSupport
import P21481.SectionAxisDecay
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped Pointwise

theorem projected_ball_unscale (W : Submodule ℝ E) {K : Set E} {d r : ℝ} (hd : 0 < d)
    (hb : closedBall (0:W) r ⊆ W.orthogonalProjectionOnto '' (d⁻¹ • K)) :
    closedBall (0:W) (r*d) ⊆ W.orthogonalProjectionOnto '' K := by
  intro x hx
  have h : d⁻¹ • x ∈ closedBall (0:W) r := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le,
      ← div_eq_inv_mul,div_le_iff₀ hd]
    exact mem_closedBall_zero_iff.mp hx
  obtain ⟨y,hy,he⟩ := hb h
  obtain ⟨z,hz,rfl⟩ := mem_smul_set.mp hy
  rw [map_smul] at he
  refine ⟨z,hz,?_⟩
  simpa only [smul_inv_smul₀ hd.ne'] using congrArg (fun w : W => d • w) he

end P21481
