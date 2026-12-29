import P21481.QuantileNormalBound
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Set E} {u : E → ℝ} {a b : ℝ}


theorem quantile_normal_limit (h : RangeTopology u X) (hm : gradient u 0 ∈ frontier X)
    (hq : ∀ t ∈ ball (0:E) 1, gradient u t ∈ slopes (ball 0 1) u t)
    {z : E} (hn : z ∈ outerNormals X (gradient u 0))
    {v : ℕ → E} (hv : ∀ i, v i ∈ ball (0:E) 1) (ht : Tendsto v atTop (𝓝 z)) :
    Tendsto (gradient u ∘ v) atTop (𝓝 (gradient u 0)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousWithinAt_iff.mp (h.1 0 (mem_ball_self one_pos))
    (ε/2) (half_pos hε)
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min one_pos hδ)
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hr'
  filter_upwards [Metric.tendsto_nhds.mp ht (r/2) (half_pos hr)] with i hi
  refine quantile_normal_bound hq (hv i) ?_ hr h1 hε ?_ hi
  swap
  · intro t ht'
    exact hh (mem_ball_zero_iff.mpr (ht'.trans_lt h1)) (by rwa [dist_zero_right,ht'])
  by_cases ha : v i ∈ outerNormals X (gradient u 0)
  · have hx : v i ∈ ball (0:E) 1 ∩ outerNormals X (gradient u 0) := ⟨hv i,ha⟩
    rw [← h.2.2.1] at hx
    simp [hx.2]
  exact hn _ (((quantile_inverse_on (h.2.2.2.2 hm).1).1 _ ⟨hv i,ha⟩).1)
end P21481
