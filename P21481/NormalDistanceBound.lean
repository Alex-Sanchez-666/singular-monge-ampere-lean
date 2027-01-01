import P21481.LateCenteredProjection
import P21481.SectionPlaneLimit
import P21481.ConvexSupport
import P21481.SectionAxisDecay
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped Pointwise
variable {d : ℕ} {L : E ≃ₗ[ℝ] E}

theorem normal_distance_bound (W : Submodule ℝ E) {A K : NonemptyCompacts E}
    (hs : (K : Set E) ⊆ W) {x : E} (hx : x ∈ (A : Set E)) :
    ‖Wᗮ.starProjection x‖ ≤ dist A K := by
  obtain ⟨y,hy,hd⟩ := K.isCompact.exists_infDist_eq_dist K.nonempty x
  have h : dist x y ≤ dist A K := by
    rw [← hd,TopologicalSpace.NonemptyCompacts.dist_eq]
    exact infDist_le_hausdorffDist_of_mem hx (edist_ne_top A K)
  have hz : Wᗮ.starProjection y = 0 := by
    rw [W.starProjection_orthogonal_val,W.starProjection_eq_self_iff.mpr (hs hy),sub_self]
  have ht := Wᗮ.norm_starProjection_apply_le (x-y)
  rw [map_sub,hz,sub_zero,← dist_eq_norm] at ht
  exact ht.trans h

end P21481
