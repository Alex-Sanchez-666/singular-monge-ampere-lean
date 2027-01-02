import P21481.SectionStrictCompactness
import P21481.InteriorSectionReduction
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D A : Set E} {u f : E → ℝ} {x z p : E} {r s R a b : ℝ}

theorem section_gap_domain [FiniteDimensional ℝ E] (ho : IsOpen D) (hc : ConvexOn ℝ D u)
    (hi : closedBall x r ⊆ D) {h : ℝ}
    (he : ∀ y ∈ D, r ≤ dist y x → h < u y - u x - ⟪p,y-x⟫) :
    let S := {y ∈ D | u y - u x - ⟪p,y-x⟫ < h}
    IsOpen S ∧ closure S ⊆ ball x r ∧
      ZeroBoundaryConvex S (sectionTilt u p (u x - ⟪p,x⟫ + h)) := by
  intro S
  let F := sectionTilt u p (u x - ⟪p,x⟫ + h)
  have hf (y : E) : F y = u y - u x - ⟪p,y-x⟫ - h := by
    unfold F sectionTilt
    rw [inner_sub_right]
    ring
  have hpos (y : E) (hy : y ∈ sphere x r) : 0 < F y := by
    rw [hf]
    exact sub_pos.mpr (he y (hi (sphere_subset_closedBall hy)) (mem_sphere.mp hy).ge)
  have eq : S = {y ∈ closedBall x r | F y < 0} := by
    ext y
    simp only [S,mem_ofPred_eq,hf,sub_neg]
    exact ⟨fun hy => ⟨mem_closedBall.mpr (le_of_not_gt fun h' =>
      (he y hy.1 h'.le).not_ge hy.2.le),hy.2⟩,fun hy => ⟨hi hy.1,hy.2⟩⟩
  have ht := sectionTilt_convex hc p (u x - ⟪p,x⟫ + h)
  have hv : ContinuousOn F (closedBall x r) := (ht.continuousOn ho).mono hi
  have hle : closure S ⊆ {y ∈ closedBall x r | F y ≤ 0} := by
    rw [eq]
    exact closure_minimal (fun _ hy => ⟨hy.1,hy.2.le⟩)
      (isClosed_closedBall.isClosed_le hv continuousOn_const)
  have hsub : closure S ⊆ ball x r := by
    intro y hy
    apply mem_ball.mpr
    exact lt_of_not_ge fun h' => (hle hy).2.not_gt
      (hpos y (mem_sphere.mpr (le_antisymm (mem_closedBall.mp (hle hy).1) h')))
  refine ⟨by rw [eq]; exact tilt_section_open hv hpos,hsub,?_,
    hv.mono (hsub.trans ball_subset_closedBall),?_⟩
  · rw [eq]
    have hcv := ht.subset hi (convex_closedBall _ _)
    exact hcv.subset (fun _ hy => hy.1) (hcv.convex_lt 0)
  intro y hy
  apply le_antisymm (hle hy.1).2
  rw [eq] at hy
  exact tilt_section_frontier hv hpos y hy
end P21481
