import P21481.SectionMidpointMin
import P21481.SectionStrictCompactness
import P21481.InteriorSectionReduction
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D A : Set E} {u f : E → ℝ} {x z p : E} {r s R a b : ℝ}

variable [FiniteDimensional ℝ E]

theorem section_midpoint_stable {v : ℕ → E → ℝ} (hr : 0 < r)
    (hi : closedBall (0:E) r ⊆ D) (hc : StrictConvexOn ℝ D u)
    (hu : ContinuousOn u (closedBall 0 r))
    (ht : TendstoUniformlyOn v u atTop (closedBall 0 r)) :
    ∃ δ > (0:ℝ), ∀ᶠ i in atTop, ∀ y ∈ sphere (0:E) r,
      δ ≤ v i 0 + v i y - 2*v i ((1/2:ℝ) • y) := by
  obtain ⟨δ,hδ,hm⟩ := section_midpoint_min hr hi hc hu
  refine ⟨δ/2,half_pos hδ,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht (δ/8) (by positivity)] with i h
  intro y hy
  have hy' := sphere_subset_closedBall hy
  have hh : (1/2:ℝ) • y ∈ closedBall (0:E) r := by
    simpa using (convex_closedBall (0:E) r) (mem_closedBall_self hr.le) hy'
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have h0 := h 0 (mem_closedBall_self hr.le)
  have h1 := h y hy'
  have h2 := h _ hh
  rw [Real.dist_eq,abs_lt] at h0 h1 h2
  linarith [hm y hy]
end P21481
