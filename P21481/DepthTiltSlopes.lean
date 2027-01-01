import P21481.InteriorTiltSlopes
import P21481.SectionPacking
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace


omit [FiniteDimensional ℝ E] in
theorem depth_tilt_slopes {D S : Set E} {w : E → ℝ} {H : ℝ} {e : E}
    (hc : ConvexOn ℝ D w) (hu : ContinuousOn w (closure S))
    (hb : IsCompact (closure S)) (hs : S ⊆ D)
    (he : e ∈ S) (hh : 0 < H) (hw : w e = -H)
    (hf : ∀ z ∈ frontier S, 0 ≤ w z) :
    {p | ∀ z ∈ S, ⟪p,z-e⟫ ≤ H/2} ⊆ slopeImage D w S := by
  intro p hp
  have hcl : closure S ⊆ {z | ⟪p,z-e⟫ ≤ H/2} :=
    closure_minimal (fun z hz => hp z hz)
      (isClosed_le (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const)
  obtain ⟨x,hx,hm⟩ := hb.exists_isMinOn ⟨e,subset_closure he⟩
    (hu.sub (continuous_const.inner continuous_id).continuousOn :
      ContinuousOn (fun z => w z - ⟪p,z⟫) (closure S))
  have hmin : w x - ⟪p,x⟫ ≤ w e - ⟪p,e⟫ := hm (subset_closure he)
  have hi : x ∈ interior S := by
    by_contra hn
    have h : ⟪p,x-e⟫ ≤ H/2 := hcl hx
    rw [inner_sub_right] at h
    linarith [hf x ⟨hx,hn⟩]
  refine ⟨x,interior_subset hi,?_⟩
  rw [← slopes_restrict hc hs hi]
  intro y hy
  have ht : w x - ⟪p,x⟫ ≤ w y - ⟪p,y⟫ := hm (subset_closure hy)
  rw [inner_sub_right]
  linarith

end P21481
