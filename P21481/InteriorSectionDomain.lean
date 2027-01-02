import P21481.AlexandrovInteriorHalf
import P21481.StrictInteriorTwo
import P21481.InteriorSectionTilt
import P21481.TiltSection
import Mathlib.Analysis.Calculus.ContDiff.RCLike
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u ρ : E → ℝ} {D : Set E} {x z p : E} {r R : ℝ}

variable [FiniteDimensional ℝ E]

/-- The level may be chosen strictly above the value at the contact
and strictly below all values on the sphere, even for an empty sphere. -/
theorem sectionTilt_level (ho : IsOpen D) (hc : StrictConvexOn ℝ D u)
    (hr : 0 < R) (hD : closedBall z R ⊆ D) :
    ∃ (p : E) (b : ℝ), sectionTilt u p b z < 0 ∧
      ∀ w ∈ sphere z R, 0 < sectionTilt u p b w := by
  have hz := hD (mem_closedBall_self hr.le)
  obtain ⟨p,hp⟩ := slopes_nonempty ho hc.convexOn hz
  by_cases hn : (sphere z R).Nonempty
  · have hsub : sphere z R ⊆ D := sphere_subset_closedBall.trans hD
    have hu := (hc.convexOn.continuousOn ho).mono hsub
    have hv : ContinuousOn (fun w => u w - ⟪p,w⟫) (sphere z R) :=
      hu.sub (by fun_prop)
    obtain ⟨w,hw,hm⟩ := (isCompact_sphere z R).exists_isMinOn hn hv
    have hne : z ≠ w := by
      intro he
      have h := mem_sphere.mp hw
      rw [he,dist_self] at h
      exact hr.ne h
    obtain ⟨b,hb,hb'⟩ := exists_between (sectionTilt_strict hc hz hp (hsub hw) hne)
    exact ⟨p,b,sub_neg.mpr hb,fun y hy => sub_pos.mpr (hb'.trans_le (hm hy))⟩
  · refine ⟨p,u z - ⟪p,z⟫ + 1,?_,fun w hw => (hn ⟨w,hw⟩).elim⟩
    unfold sectionTilt
    linarith

theorem sectionTilt_domain (ho : IsOpen D) (hc : StrictConvexOn ℝ D u)
    (hr : 0 < R) (hD : closedBall z R ⊆ D) :
    ∃ (p : E) (b : ℝ) (S : Set E), IsOpen S ∧ z ∈ S ∧
      closure S ⊆ closedBall z R ∧ ZeroBoundaryConvex S (sectionTilt u p b) := by
  obtain ⟨p,b,hz,hpos⟩ := sectionTilt_level ho hc hr hD
  let f := sectionTilt u p b
  let S := {w ∈ closedBall z R | f w < 0}
  have ht : ContinuousOn f (closedBall z R) :=
    (((hc.convexOn.continuousOn ho).mono hD).sub (by fun_prop)).sub continuousOn_const
  have hs : closure S ⊆ closedBall z R :=
    closure_minimal (fun _ hw => hw.1) isClosed_closedBall
  have hf := (sectionTilt_convex hc.convexOn p b).subset hD (convex_closedBall _ _)
  refine ⟨p,b,S,tilt_section_open ht hpos,⟨mem_closedBall_self hr.le,hz⟩,hs,
    hf.subset (fun _ hw => hw.1) (hf.convex_lt 0),ht.mono hs,?_⟩
  intro w hw
  have hle : closure S ⊆ {y ∈ closedBall z R | f y ≤ 0} :=
    closure_minimal (fun _ hy => ⟨hy.1,hy.2.le⟩)
      (isClosed_closedBall.isClosed_le ht continuousOn_const)
  exact le_antisymm (hle hw.1).2 (tilt_section_frontier ht hpos w hw)

end P21481
