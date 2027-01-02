import P21481.SectionNormalization
import P21481.SectionChartHolder
import P21481.SectionUniformVolume
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}


omit [NormedAddCommGroup E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem section_freeze_density {S : ℕ → Set E} {F : ℕ → E → ℝ} {c : ℝ}
    {r : ℕ → ℝ} {H : ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hf : ∀ i, ∀ y ∈ S i, |F i y - c| ≤ H * Real.sqrt (r i)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ y ∈ S i, |F i y - c| ≤ ε := by
  have ht : Tendsto (fun i => H * Real.sqrt (r i)) atTop (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp hr).const_mul H
  intro ε he
  filter_upwards [ht.eventually (gt_mem_nhds he)] with i hi
  exact fun y hy => (hf i y hy).trans hi.le

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem section_minimum_limit {S : ℕ → Set E} {v : ℕ → E → ℝ} {G : E → ℝ}
    (ht : TendstoLocallyUniformly (fun i y => -(S i).indicator (v i) y) G atTop)
    (hi : ∀ i, (0:E) ∈ S i) (hv : ∀ i y, y ∈ S i → v i 0 ≤ v i y)
    (hn : ∀ i, v i 0 ≤ 0) : ∀ y, G y ≤ G 0 := by
  intro y
  have hl (x : E) := ht.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)
  apply le_of_tendsto_of_tendsto (hl y) (hl 0)
  filter_upwards with i
  simp only [indicator_of_mem (hi i),neg_le_neg_iff]
  by_cases hy : y ∈ S i
  · rw [indicator_of_mem hy]
    exact hv i y hy
  rw [indicator_of_notMem hy]
  exact hn i
end P21481
