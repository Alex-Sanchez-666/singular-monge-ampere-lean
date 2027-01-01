import P21481.ConvexRegions
import P21481.TangentScale
open Set Metric Filter Topology
open scoped Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {A D : Set E} {u : E → ℝ}

theorem compact_slope_image_of_bound (hk : IsCompact A) (hu : ContinuousOn u A)
    {M : ℝ} (hb : ∀ x ∈ A, ∀ y ∈ slopes D u x, ‖y‖ ≤ M) :
    IsCompact (slopeImage D u A) := by
  let G := {p : E × E | p.2 ∈ restrictedSlopes A D u p.1}
  have hg : IsClosed G := isClosed_restrictedSlopes_graph hk.isClosed hu
  have hsub : G ⊆ A ×ˢ closedBall (0:E) M := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    exact ⟨hx,mem_closedBall_zero_iff.mpr (hb x hx y hy)⟩
  have he : Prod.snd '' G = slopeImage D u A := by
    ext y
    constructor
    · rintro ⟨⟨x,z⟩,⟨hx,hz⟩,rfl⟩
      exact ⟨x,hx,hz⟩
    rintro ⟨x,hx,hy⟩
    exact ⟨(x,y),⟨hx,hy⟩,rfl⟩
  rw [← he]
  exact ((hk.prod (isCompact_closedBall _ _)).of_isClosed_subset hg hsub).image continuous_snd

theorem compact_entire_slope_image (hk : IsCompact A) (hc : ConvexOn ℝ univ u) :
    IsCompact (slopeImage univ u A) := by
  obtain ⟨R,_,hr⟩ := hk.isBounded.exists_pos_norm_le
  have hu := hc.continuousOn isOpen_univ
  obtain ⟨M,_,hm⟩ := (isCompact_slopeRegion_of_lt (lt_add_one R) (subset_univ _)
    (hu.mono (subset_univ _))).isBounded.exists_pos_norm_le
  exact compact_slope_image_of_bound hk (hu.mono (subset_univ _))
    (M:=M) (fun x hx y hy => hm y ⟨x,hr x hx,hy⟩)
end P21481
