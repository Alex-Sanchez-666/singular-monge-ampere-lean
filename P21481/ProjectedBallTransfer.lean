import P21481.ProjectedBallOfTests
import P21481.ProjectedBallLift
import P21481.BodyGain
import P21481.SectionPlaneLimit
import P21481.ConvexSupport
import P21481.SectionAxisDecay
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace

theorem projected_ball_transfer (V W : Submodule ℝ E) {K L : NonemptyCompacts E}
    (hc : Convex ℝ (L : Set E)) {r D δ s : ℝ} (hr : 0 ≤ r)
    (hd : ∀ x ∈ (K : Set E), ‖x‖ ≤ D)
    (hb : closedBall (0:V) r ⊆ V.orthogonalProjectionOnto '' (K : Set E))
    (hp : dist V.starProjection W.starProjection ≤ δ)
    (hs : s ≤ r - δ*(D+r) - dist K L) :
    closedBall (0:W) s ⊆ W.orthogonalProjectionOnto '' (L : Set E) := by
  apply projected_ball_of_tests W hc L.isCompact L.nonempty
  intro z hz hu
  obtain ⟨x,hx,h⟩ := projected_ball_lift V W hr hd hb hp z hz hu
  have hx' : ⟪x,z⟫ - 0 ≤ bodyGain K z 0 := (bodyGain_greatest K z 0).2 ⟨x,hx,rfl⟩
  obtain ⟨y,hy,he⟩ := (bodyGain_greatest L z 0).1
  change ⟪y,z⟫ - 0 = bodyGain L z 0 at he
  have ht := bodyGain_le_dist K L z 0
  rw [hu,mul_one] at ht
  exact ⟨y,hy,by linarith⟩

end P21481
