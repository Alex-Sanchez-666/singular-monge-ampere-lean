import P21481.NonnormalConnected
import P21481.RankImageClosed
import P21481.StrictImage
open Set Metric Filter Topology
open scoped RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {V : Submodule ℝ E} {e x y : E} {W : Set V}

variable {C : Set E} {F : E → E} {J : E → E →L[ℝ] E} {d : ℕ}

/-- A homogeneous monotone map covers every nonnormal rank. Compactness
of the closed sublevel replaces a minimization on the sides of the cone. -/
theorem homogeneous_rank_image (hd : 0 < d) (he : ‖e‖ = 1)
    (ho : IsOpen C) (hne : C.Nonempty) (hp : ∀ z ∈ C, 0 < ⟪e,z⟫)
    (hC : ∀ z ∈ C, ∀ r : ℝ, 0 < r → r • z ∈ C)
    (hF : ∀ z ∈ C, ∀ r : ℝ, 0 < r → F (r • z) = r^d • F z)
    (hm : ∀ y ∈ C, ∀ z ∈ C, ⟪F y - F z,y-z⟫ ≥ 0)
    (hpos : ∀ z ∈ C, 0 < ⟪F z,z⟫)
    (hb : Bornology.IsBounded (rankSublevel C F))
    (hs : closure (rankSublevel C F) ⊆ insert 0 C)
    (hj : ∀ z ∈ C, HasStrictFDerivAt F (J z) z)
    (hn : ∀ z ∈ C, (J z).det ≠ 0) :
    F '' rankSublevel C F = ball (0:E) 1 \ outerNormals C 0 := by
  have hc : ∀ z ∈ C, ContinuousAt F z := fun z hz => (hj z hz).hasFDerivAt.continuousAt
  have hsub : F '' rankSublevel C F ⊆ ball (0:E) 1 \ outerNormals C 0 := by
    rintro _ ⟨y,hy,rfl⟩
    refine ⟨mem_ball_zero_iff.mpr hy.2,fun h => ?_⟩
    have hh := h y hy.1
    rw [sub_zero] at hh
    exact (hpos y hy.1).not_ge hh
  have hx : IsOpen (rankSublevel C F) := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact inter_mem (ho.mem_nhds hz.1) ((hc z hz.1).norm.eventually (gt_mem_nhds hz.2))
  have hi := open_strict_image hx (fun z hz => hj z hz.1) (fun z hz => hn z hz.1)
  apply Subset.antisymm hsub
  apply (nonnormal_connected hne he hp).subset_of_closure_inter_subset hi _
    (rankSublevel_image_closed hd hC hF hm hb hs hc)
  obtain ⟨y,hy⟩ := hne
  obtain ⟨r,hr⟩ := (rankSublevel_short hd hC hF hy).exists
  have hw := mem_image_of_mem F hr
  exact ⟨_,hsub hw,hw⟩
end P21481
