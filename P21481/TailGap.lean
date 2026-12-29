import P21481.BlowupData
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [NeZero d]
  {u : E → ℝ} (q : SectionBlowup u d)

theorem tail_gap {b : ℝ} (hb : 0 < b) (N : ℕ) :
    ∀ᶠ n in atTop, ∀ i : Fin d, q.k ≤ i.val →
      (q.p n).l i / (q.p n).l 0 ≤ b^N * b := by
  apply eventually_all.mpr
  intro i
  by_cases hi : q.k ≤ i.val
  · have hg := q.gap 0 i q.rankPos hi
    filter_upwards [hg.eventually (gt_mem_nhds (show 0 < b^N*b by positivity))] with n hn
    exact fun _ => le_of_lt hn
  exact Eventually.of_forall fun _ h => (hi h).elim
end P21481
