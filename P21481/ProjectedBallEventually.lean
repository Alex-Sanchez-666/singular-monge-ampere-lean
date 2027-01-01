import P21481.ProjectedBallTransfer
import P21481.SectionPlaneLimit
import P21481.ConvexSupport
import P21481.SectionAxisDecay
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace

theorem projected_ball_eventually {V : Submodule ℝ E} {W : ℕ → Submodule ℝ E}
    {K : NonemptyCompacts E} {L : ℕ → NonemptyCompacts E}
    (hc : ∀ n, Convex ℝ (L n : Set E)) (hl : Tendsto L atTop (𝓝 K))
    (hw : Tendsto (fun n => (W n).starProjection) atTop (𝓝 V.starProjection))
    {r s : ℝ} (hr : 0 < r) (hs : s < r)
    (he : (K : Set E) = V.subtype '' closedBall 0 r) :
    ∀ᶠ n in atTop, closedBall (0:W n) s ⊆ (W n).orthogonalProjectionOnto '' (L n : Set E) := by
  have hd (x) (hx : x ∈ (K : Set E)) : ‖x‖ ≤ r := by
    rw [he] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact mem_closedBall_zero_iff.mp hy
  have hb : closedBall (0:V) r ⊆ V.orthogonalProjectionOnto '' (K : Set E) := by
    rw [he]
    exact fun y hy => ⟨_,⟨y,hy,rfl⟩,V.orthogonalProjectionOnto_mem_subspace_eq_self y⟩
  have ht : Tendsto (fun n => r - dist V.starProjection (W n).starProjection * (r+r) -
      dist K (L n)) atTop (𝓝 r) := by
    simpa using ((tendsto_const_nhds (x:=r)).sub
      (((tendsto_const_nhds (x:=V.starProjection)).dist hw).mul_const (r+r))).sub
      ((tendsto_const_nhds (x:=K)).dist hl)
  filter_upwards [ht.eventually (lt_mem_nhds hs)] with n hn
  exact projected_ball_transfer V (W n) (hc n) hr.le hd hb le_rfl (le_of_lt hn)

end P21481
