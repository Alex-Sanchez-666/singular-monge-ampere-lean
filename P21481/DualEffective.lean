import P21481.SectionInteriorRank
import P21481.ShortPlane
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The effective domain of the convex conjugate, as a union of positive sublevels. -/
def dualEffective (f : E → ℝ) : Set E :=
  {y | ∃ t > (0:ℝ), y ∈ sectionAt univ f t}

omit [FiniteDimensional ℝ E] in
theorem dualEffective_iff (f : E → ℝ) (y : E) :
    y ∈ dualEffective f ↔ BddAbove (range fun x => ⟪y,x⟫ - f x) := by
  constructor
  · rintro ⟨t,_,ht⟩
    refine ⟨t,?_⟩
    rintro _ ⟨x,rfl⟩
    exact ht x (mem_univ _)
  rintro ⟨t,ht⟩
  exact ⟨max t 1,one_pos.trans_le (le_max_right _ _),fun x _ =>
    (ht (mem_range_self x)).trans (le_max_left _ _)⟩

omit [FiniteDimensional ℝ E] in
theorem dualEffective_convex (f : E → ℝ) : Convex ℝ (dualEffective f) := by
  rintro x ⟨s,hs,hx⟩ y ⟨t,_,hy⟩ a b ha hb he
  exact ⟨max s t,hs.trans_le (le_max_left _ _),sectionAt_convex univ f _
    (sectionAt_mono (le_max_left _ _) hx) (sectionAt_mono (le_max_right _ _) hy) ha hb he⟩

theorem framed_interior (f : E → ℝ) (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E)
    (hf : SectionFrames f L a) {t : ℝ} (ht : 0 < t) :
    (interior (sectionAt univ f t)).Nonempty := by
  have ho : IsOpenMap (L t) := (L t).toContinuousLinearEquiv.toHomeomorph.isOpenMap
  have hsub : L t '' ball (a t) 1 ⊆ sectionAt univ f t :=
    image_subset_iff.mpr (ball_subset_closedBall.trans (hf t ht).1)
  exact ⟨_,interior_maximal hsub (ho _ isOpen_ball) (mem_image_of_mem _ (mem_ball_self one_pos))⟩

theorem dualEffective_closure (f : E → ℝ) (hc : ConvexOn ℝ univ f)
    (h0 : f 0 = 0) (hn : ∀ x, 0 ≤ f x)
    (L : ℝ → E ≃ₗ[ℝ] E) (a : ℝ → E) (hf : SectionFrames f L a) :
    closure (dualEffective f) = closure (slopeImage univ f univ) := by
  apply Subset.antisymm
  · apply closure_minimal _ isClosed_closure
    rintro y ⟨t,ht,hy⟩
    have he := (sectionAt_convex univ f t).closure_interior_eq_closure_of_nonempty_interior
      (framed_interior f L a hf ht)
    have hsub : interior (sectionAt univ f t) ⊆ slopeImage univ f univ := by
      intro z hz
      obtain ⟨x,hx⟩ := section_interior_has_rank hc h0 hz
      exact ⟨x,mem_univ _,hx⟩
    apply closure_mono hsub
    rw [he]
    exact subset_closure hy
  apply closure_mono
  rintro y ⟨x,_,hx⟩
  exact ⟨max (‖x‖*‖y‖) 1,one_pos.trans_le (le_max_right _ _),
    sectionAt_mono (le_max_left _ _) (slope_mem_section hx (hn x))⟩

end P21481
