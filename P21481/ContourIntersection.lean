import P21481.ContourInverse
import P21481.ContourMedian
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Set E} {u : E → ℝ} {a b : ℝ}

theorem contour_intersection (h : RangeTopology u X) (ho : IsOpen X)
    (hc : Convex ℝ X) (hm : gradient u 0 ∈ frontier X)
    (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) (hb' : b < 1) (hne : a ≠ b) :
    gradient u '' sphere (0:E) a ∩ gradient u '' sphere (0:E) b = {gradient u 0} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨contour_contains_median h ho hc hm ha ha',contour_contains_median h ho hc hm hb hb'⟩)
  rintro y ⟨⟨x,hx,hxy⟩,⟨z,hz,hzy⟩⟩
  rw [mem_singleton_iff]
  by_contra hn
  have hinv (v : E) (hv : v ∈ ball (0:E) 1) (hv' : gradient u v = y) :
      gradient (dualBall u) y = v := by
    have hN : v ∉ outerNormals X (gradient u 0) := by
      intro hN
      have hh : v ∈ ball (0:E) 1 ∩ outerNormals X (gradient u 0) := ⟨hv,hN⟩
      rw [← h.2.2.1] at hh
      exact hn (hv'.symm.trans hh.2)
    rw [← hv']
    exact ((quantile_inverse_on (h.2.2.2.2 hm).1).1 _ ⟨hv,hN⟩).2
  have he := (hinv x (closedBall_subset_ball ha' (sphere_subset_closedBall hx)) hxy).symm.trans
    (hinv z (closedBall_subset_ball hb' (sphere_subset_closedBall hz)) hzy)
  exact hne ((mem_sphere_zero_iff_norm.mp hx).symm.trans
    ((congrArg norm he).trans (mem_sphere_zero_iff_norm.mp hz)))
end P21481
