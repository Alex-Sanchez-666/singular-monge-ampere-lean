import P21481.ContourMapBijective
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Set E} {u : E → ℝ} {a b : ℝ}


theorem compact_rank_descent {Q T : E → E} {S : Set E}
    (hs : S ⊆ Q '' ball (0:E) 1)
    (hl : ∀ y ∈ S, ∀ z ∈ closedBall (0:E) 1, ∀ v : ℕ → E,
      (∀ i, v i ∈ ball (0:E) 1) → Tendsto v atTop (𝓝 z) →
      Tendsto (Q ∘ v) atTop (𝓝 y) → Tendsto (T ∘ Q ∘ v) atTop (𝓝 (T y))) :
    ContinuousOn T S := by
  intro y hy
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  by_contra h
  push Not at h
  have hc : y ∈ closure {x ∈ S | ε ≤ dist (T x) (T y)} := by
    rw [Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨x,hx,hd,he⟩ := h δ hδ
    exact ⟨x,⟨hx,he⟩,by rwa [dist_comm]⟩
  obtain ⟨w,hw,ht⟩ := mem_closure_iff_seq_limit.mp hc
  choose v hv he using fun i => hs (hw i).1
  obtain ⟨z,hz,φ,hφ,hv'⟩ := (isCompact_closedBall (0:E) 1).tendsto_subseq
    (fun i => ball_subset_closedBall (hv i))
  have hq : Q ∘ (v ∘ φ) = w ∘ φ := funext fun i => he (φ i)
  have hh := hl y hy z hz (v ∘ φ) (fun i => hv (φ i)) hv'
    (by rw [hq]; exact ht.comp hφ.tendsto_atTop)
  rw [hq] at hh
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp hh ε hε).exists
  exact (hw (φ i)).2.not_gt hi
end P21481
