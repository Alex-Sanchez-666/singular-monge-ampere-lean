import P21481.ProjectedBallLift
import P21481.ProjectedBallOfTests
import P21481.DiameterContinuity
import P21481.SectionPlaneLimit
import P21481.ConvexSupport
import P21481.SectionAxisDecay
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem projected_ball_between (V W : Submodule ℝ E) {u : E → ℝ} (hn : ∀ z, 0 ≤ u z)
    (hk : ∀ t : ℝ, 0 < t → IsCompact (sectionAt univ u t))
    {s t H c : ℝ} (hs : 0 < s) (hh : 1 ≤ H) (ht : t ∈ Icc s (H*s)) (hc : 0 < c)
    (hb : closedBall (0:V) (c * diam (sectionAt univ u s)) ⊆
      V.orthogonalProjectionOnto '' sectionAt univ u s)
    (hp : dist V.starProjection W.starProjection ≤ c / (2*(1+c))) :
    closedBall (0:W) (c/(2*H) * diam (sectionAt univ u t)) ⊆
      W.orthogonalProjectionOnto '' sectionAt univ u t := by
  have hz : (0:E) ∈ sectionAt univ u s := by
    intro z _
    rw [inner_zero_left]
    linarith [hn z]
  have hd (x) (hx : x ∈ sectionAt univ u s) : ‖x‖ ≤ diam (sectionAt univ u s) := by
    simpa using dist_le_diam_of_mem (hk s hs).isBounded hx hz
  have hsub := sectionAt_mono (D:=univ) (u:=u) ht.1
  have hd' : diam (sectionAt univ u t) ≤ H * diam (sectionAt univ u s) :=
    (section_diam_scale (fun z _ => hn z) hk hs ht.1).trans
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ hs).mpr ht.2) diam_nonneg)
  have hH := zero_lt_one.trans_le hh
  apply projected_ball_of_tests W (sectionAt_convex _ _ _) (hk _ (hs.trans_le ht.1)) ⟨_,hsub hz⟩
  intro z hzm hu
  obtain ⟨x,hx,h⟩ := projected_ball_lift V W (mul_nonneg hc.le diam_nonneg) hd hb hp z hzm hu
  refine ⟨x,hsub hx,?_⟩
  refine (mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ c/(2*H))).trans ?_
  refine le_trans (le_of_eq ?_) h
  field_simp
  ring

end P21481
