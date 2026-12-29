import P21481.ContourMap
import P21481.CompactImageDescend
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Set E} {u : E → ℝ} {a b : ℝ}

variable {p n : E}

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem translated_ball (a : ℝ) (c : E) :
    Nonempty (closedBall (0:E) a ≃ₜ closedBall c a) := by
  have hf : ∀ x ∈ closedBall (0:E) a, x+c ∈ closedBall c a := by
    intro x hx
    simpa [mem_closedBall,dist_eq_norm] using hx
  have hg : ∀ x ∈ closedBall c a, x-c ∈ closedBall (0:E) a := by
    intro x hx
    simpa [mem_closedBall,dist_eq_norm] using hx
  exact ⟨{
    toFun := fun x => ⟨x.val+c,hf _ x.property⟩
    invFun := fun y => ⟨y.val-c,hg _ y.property⟩
    left_inv := fun x => Subtype.ext (add_sub_cancel_right x.val c)
    right_inv := fun y => Subtype.ext (sub_add_cancel y.val c)
    continuous_toFun := (continuous_subtype_val.add continuous_const).subtype_mk _
    continuous_invFun := (continuous_subtype_val.sub continuous_const).subtype_mk _ }⟩

theorem contourMap_images (h : RangeTopology u X) (hm : gradient u 0 ∈ frontier X)
    (ha : CollapseAxis (outerNormals X (gradient u 0)) p n) (hr : 0 < a) (hr' : a < 1) :
    let C := gradient u '' closedBall (0:E) a
    let T := contourMap X u p n
    T '' C = closedBall (-(a • n)) a ∧
    T '' (gradient u '' sphere (0:E) a) = sphere (-(a • n)) a ∧
    Nonempty (closedBall (0:E) a ≃ₜ C) := by
  intro C T
  have hi : closedBall (0:E) a ⊆ ball (0:E) 1 := closedBall_subset_ball hr'
  have he := (contourMap_comp h hm ha).mono hi
  have hb : T '' C = closedBall (-(a • n)) a := by
    unfold T C
    rw [← image_comp,he.image_eq,ha.rank_closedBall hr]
  refine ⟨hb,?_,?_⟩
  · unfold T
    rw [← image_comp,(he.mono sphere_subset_closedBall).image_eq,ha.rank_sphere hr]
  obtain ⟨F⟩ := compact_image_descend (isCompact_closedBall (0:E) a) (h.1.mono hi)
    (ha.rank_continuous.continuousOn.congr he)
    ((contourMap_injective h hm ha).mono (image_mono hi)) hb
  obtain ⟨G⟩ := translated_ball a (-(a • n))
  exact ⟨G.trans F.symm⟩
end P21481
