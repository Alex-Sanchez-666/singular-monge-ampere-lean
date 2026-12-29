import P21481.BoundaryQuantileImage
import P21481.CompactRankDescent
import P21481.QuantileNormalLimit
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Set E} {u : E → ℝ} {a b : ℝ}


theorem contourMap_inverse_continuous {p n : E} (h : RangeTopology u X)
    (hm : gradient u 0 ∈ frontier X) (ha : CollapseAxis (outerNormals X (gradient u 0)) p n)
    (hq : ∀ t ∈ ball (0:E) 1, gradient u t ∈ slopes (ball 0 1) u t)
    {G : E → E} (hg : LeftInvOn G (contourMap X u p n) (insert (gradient u 0) X)) :
    ContinuousOn G (insert 0 (ball (-n) 1)) := by
  let R := tangentRank (outerNormals X (gradient u 0)) p n
  have he : EqOn (G ∘ R) (gradient u) (ball (0:E) 1) := by
    intro x hx
    have hi := mem_image_of_mem (gradient u) hx
    rw [boundary_quantile_image h hm] at hi
    exact (congrArg G ((contourMap_comp h hm ha) hx).symm).trans (hg hi)
  apply compact_rank_descent ha.rank_ball.symm.subset
  intro y hy z _ v hv ht ht'
  have hz : R z = y := tendsto_nhds_unique ((ha.rank_continuous.tendsto z).comp ht) ht'
  suffices hh : Tendsto (gradient u ∘ v) atTop (𝓝 (G y)) from
    hh.congr (fun i => (he (hv i)).symm)
  rcases mem_insert_iff.mp hy with rfl|hy
  · have h0 := hg (mem_insert (gradient u 0) X)
    rw [contourMap_median] at h0
    rw [h0]
    exact quantile_normal_limit h hm hq ((ha.rank_zero z).mp hz) hv ht
  obtain ⟨hp,hr⟩ := (tangent_open_iff ha.unit y).mp hy
  have hn : z ∉ outerNormals X (gradient u 0) := by
    intro hn
    have h0 : y = 0 := hz.symm.trans ((ha.rank_zero z).mpr hn)
    simp [h0] at hp
  have hb : z ∈ ball (0:E) 1 := by
    rw [← hz] at hr
    exact mem_ball_zero_iff.mpr ((ha.rank_radius hn).2.symm.trans_lt hr)
  rw [← hz,show G (R z) = gradient u z from he hb]
  exact ((h.1 z hb).continuousAt (isOpen_ball.mem_nhds hb)).tendsto.comp ht
end P21481
