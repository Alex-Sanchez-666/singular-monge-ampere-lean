import P21481.PolarInclusion
import P21481.Restriction
open Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace


omit [FiniteDimensional ℝ E] in
theorem interior_tilt_slopes {D S : Set E} {u : E → ℝ} {h : ℝ}
    (hc : ConvexOn ℝ D u) (hu : ContinuousOn u (closure S))
    (hb : IsCompact (closure S)) (hs : S ⊆ D)
    (hz : (0:E) ∈ S) (h0 : u 0 = 0) (hh : 0 < h)
    (hf : ∀ z ∈ frontier S, h ≤ u z) {p : E}
    (hp : ∀ z ∈ closure S, ⟪p,z⟫ ≤ h/2) : p ∈ slopeImage D u S := by
  obtain ⟨x,hx,hm⟩ := hb.exists_isMinOn ⟨0,subset_closure hz⟩
    (hu.sub (continuous_const.inner continuous_id).continuousOn :
      ContinuousOn (fun z => u z - ⟪p,z⟫) (closure S))
  have hmin : u x - ⟪p,x⟫ ≤ u 0 - ⟪p,(0:E)⟫ := hm (subset_closure hz)
  rw [h0,inner_zero_right] at hmin
  have hi : x ∈ interior S := by
    by_contra hn
    linarith [hf x ⟨hx,hn⟩,hp x hx]
  refine ⟨x,interior_subset hi,?_⟩
  rw [← slopes_restrict hc hs hi]
  intro y hy
  have ht : u x - ⟪p,x⟫ ≤ u y - ⟪p,y⟫ := hm (subset_closure hy)
  rw [inner_sub_right]
  linarith

end P21481
