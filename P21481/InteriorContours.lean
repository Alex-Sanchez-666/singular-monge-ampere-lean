import P21481.RangeTopology
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Set E} {u : E → ℝ} {a b : ℝ}

theorem interior_contours (h : RangeTopology u X) (hm : gradient u 0 ∈ X)
    (ha : a < 1) :
    Nonempty ((closedBall (0:E) a) ≃ₜ (gradient u '' closedBall (0:E) a)) ∧
    gradient (dualBall u) '' (gradient u '' sphere (0:E) a) = sphere (0:E) a := by
  obtain ⟨H,hq,hf⟩ := h.2.2.2.1 hm
  have hi : closedBall (0:E) a ⊆ ball (0:E) 1 := closedBall_subset_ball ha
  have hx : gradient u '' closedBall (0:E) a ⊆ X := by
    rintro _ ⟨x,hx,rfl⟩
    rw [← show (H ⟨x,hi hx⟩ : E) = gradient u x from hq _]
    exact (H _).property
  have hleft (x : E) (h : x ∈ closedBall (0:E) a) :
      gradient (dualBall u) (gradient u x) = x := by
    rw [← show (H ⟨x,hi h⟩ : E) = gradient u x from hq _,← hf,H.symm_apply_apply]
  have hright (y : E) (h : y ∈ gradient u '' closedBall (0:E) a) :
      gradient (dualBall u) y ∈ closedBall (0:E) a ∧ gradient u (gradient (dualBall u) y) = y := by
    obtain ⟨x,hx,rfl⟩ := h
    rw [hleft x hx]
    exact ⟨hx,rfl⟩
  constructor
  · exact ⟨{
      toFun := fun x => ⟨gradient u x,mem_image_of_mem _ x.property⟩
      invFun := fun y => ⟨gradient (dualBall u) y,(hright _ y.property).1⟩
      left_inv := fun x => Subtype.ext (hleft _ x.property)
      right_inv := fun y => Subtype.ext (hright _ y.property).2
      continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp (h.1.mono hi)).subtype_mk _
      continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp (h.2.1.mono hx)).subtype_mk _ }⟩
  ext x
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    rwa [hleft z (sphere_subset_closedBall hz)]
  intro hx'
  exact ⟨_,mem_image_of_mem _ hx',hleft _ (sphere_subset_closedBall hx')⟩
end P21481
