import P21481.ScalarSectionRadius
import P21481.BodyGainLimit
import P21481.JointLocalLimit
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem full_dual_sections {G : E → ℝ} (h0 : G 0 = 0) (hn : ∀ y, 0 ≤ G y)
    (hs : ∀ y, (slopes univ G y).Nonempty) (hr : ∀ x, ∃ y, x ∈ slopes univ G y) :
    ConvexOn ℝ univ (entireDual G) ∧ (∀ x, 0 ≤ entireDual G x) ∧ entireDual G 0 = 0 ∧
    ∀ v, sectionAt univ (entireDual G) v = {y | G y ≤ v} := by
  have hm (x : E) : x ∈ sectionAt univ G (entireDual G x) := by
    obtain ⟨y,hy⟩ := hr x
    rw [entireDual_eq hy]
    intro z hz
    have h := hy z hz
    rw [inner_sub_right] at h
    linarith
  have hp (x : E) : 0 ≤ entireDual G x := by simpa [h0] using hm x 0 (mem_univ _)
  refine ⟨⟨convex_univ,?_⟩,hp,le_antisymm (ciSup_le fun z => ?_) (hp 0),?_⟩
  · intro x _ y _ a b ha hb hab
    exact (entireDual_convex G (max (entireDual G x) (entireDual G y))).2
      (sectionAt_mono (le_max_left _ _) (hm x)) (sectionAt_mono (le_max_right _ _) (hm y))
      ha hb hab
  · simpa using hn z
  intro v
  ext y
  constructor
  · intro h
    obtain ⟨x,hx⟩ := hs y
    have he := h x (mem_univ _)
    rw [entireDual_eq hx,real_inner_comm x y] at he
    change G y ≤ v
    linarith
  intro hy x _
  have h := hm x y (mem_univ _)
  rw [real_inner_comm y x] at h
  change G y ≤ v at hy
  linarith

end P21481
