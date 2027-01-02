import P21481.SectionStrictCompactness
import P21481.InteriorSectionReduction
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D A : Set E} {u f : E → ℝ} {x z p : E} {r s R a b : ℝ}

variable [FiniteDimensional ℝ E]

theorem section_midpoint_min (hr : 0 < r) (hi : closedBall (0:E) r ⊆ D)
    (hc : StrictConvexOn ℝ D u) (hu : ContinuousOn u (closedBall 0 r)) :
    ∃ δ > (0:ℝ), ∀ y ∈ sphere (0:E) r, δ ≤ u 0 + u y - 2*u ((1/2:ℝ) • y) := by
  have hs : sphere (0:E) r ⊆ closedBall 0 r := sphere_subset_closedBall
  have hh (y : E) (hy : y ∈ sphere (0:E) r) : (1/2:ℝ) • y ∈ closedBall (0:E) r := by
    simpa using (convex_closedBall (0:E) r) (mem_closedBall_self hr.le) (hs hy)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rcases (sphere (0:E) r).eq_empty_or_nonempty with h|h
  · exact ⟨1,one_pos,by simp [h]⟩
  have ht : ContinuousOn (fun y => u 0 + u y - 2*u ((1/2:ℝ) • y)) (sphere 0 r) :=
    (continuousOn_const.add (hu.mono hs)).sub
      (continuousOn_const.mul (hu.comp (by fun_prop) hh))
  obtain ⟨y,hy,hm⟩ := (isCompact_sphere (0:E) r).exists_isMinOn h ht
  refine ⟨_,?_,fun _ hw => hm hw⟩
  have hn : (0:E) ≠ y := by
    intro he
    have he' := mem_sphere.mp hy
    rw [← he,dist_self] at he'
    exact hr.ne he'
  have he := hc.2 (hi (mem_closedBall_self hr.le)) (hi (hs hy)) hn
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  simp only [smul_zero,zero_add,smul_eq_mul] at he
  linarith
end P21481
