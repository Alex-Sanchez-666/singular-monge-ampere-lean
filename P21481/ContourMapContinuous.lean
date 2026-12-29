import P21481.BoundaryQuantileImage
import P21481.CompactRankDescent
import P21481.Graph
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Set E} {u : E → ℝ} {a b : ℝ}


theorem contourMap_continuous {p n : E} (h : RangeTopology u X) (hm : gradient u 0 ∈ frontier X)
    (ha : CollapseAxis (outerNormals X (gradient u 0)) p n)
    (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hq : ∀ t ∈ ball (0:E) 1, gradient u t ∈ slopes (ball 0 1) u t)
    (hn : slopes univ (dualBall u) (gradient u 0) ⊆ outerNormals X (gradient u 0))
    (hd : ∀ y ∈ X, slopes univ (dualBall u) y = {gradient (dualBall u) y}) :
    ContinuousOn (contourMap X u p n) (insert (gradient u 0) X) := by
  apply compact_rank_descent (boundary_quantile_image h hm).symm.subset
  intro y hy z _ v hv ht ht'
  have hg := isClosed_restrictedSlopes_graph (D := univ) isClosed_univ
    (dualBall_lipschitz hc).continuous.continuousOn
  have hz : z ∈ slopes univ (dualBall u) y :=
    (hg.mem_of_tendsto (ht'.prodMk_nhds ht) (Eventually.of_forall fun i =>
      ⟨mem_univ _,dualBall_slope hc (hv i) (hq _ (hv i))⟩)).2
  have he : tangentRank (outerNormals X (gradient u 0)) p n z = contourMap X u p n y := by
    rcases mem_insert_iff.mp hy with rfl|hy
    · rw [contourMap_median]
      exact (ha.rank_zero z).mpr (hn hz)
    rw [hd y hy,mem_singleton_iff] at hz
    have hi := (quantile_inverse_on (h.2.2.2.2 hm).1).2 y hy
    rw [hz,← (contourMap_comp h hm ha) hi.1.1,Function.comp_apply,hi.2]
  rw [← he]
  exact ((ha.rank_continuous.tendsto z).comp ht).congr
    (fun i => ((contourMap_comp h hm ha) (hv i)).symm)
end P21481
