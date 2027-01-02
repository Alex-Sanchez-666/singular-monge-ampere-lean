import P21481.RankSlopePatch
import P21481.RankPatchTail
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem rank_uniform_slopes (μ : Measure E) [μ.IsAddHaarMeasure] (P : Measure E)
    [IsProbabilityMeasure P] {F : ℕ → E → ℝ} {q : ℕ → E → E}
    (hc : ∀ n, ConvexOn ℝ (ball (0:E) 1) (F n))
    (hm : ∀ n, Measurable (q n))
    (he : ∀ n, (rankLaw μ).map (gradient (F n)) = P.map (q n))
    (hb : ∀ y n, ‖q n y‖ ≤ ‖y‖ + ‖y‖) {r : ℝ} (hr : r < 1) :
    ∃ L > (0:ℝ), ∀ n x, ‖x‖ ≤ r → ∀ p ∈ slopes (ball 0 1) (F n) x, ‖p‖ ≤ L := by
  let d := (1-r)/3
  have hd : 0 < d := by unfold d; linarith
  obtain ⟨M,hM,ht⟩ := rank_patch_tail μ P hd
  refine ⟨3*M,by positivity,?_⟩
  intro n x hx p hp
  by_contra! h
  have hn : p ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨z,hz,hq⟩ := rank_slope_patch hx hd (by unfold d; linarith) hn hp
  have hlt := ht z hz (q n) (hm n) (fun y => hb y n)
  rw [← he n,Measure.map_apply (gradient_measurable _) (measurableSet_lt measurable_const measurable_norm)] at hlt
  apply hlt.not_ge
  apply measure_mono_ae
  filter_upwards [gradient_selection μ (hc n)] with y hy hyz
  change M < ‖gradient (F n) y‖
  linarith [hq y hyz _ hy]
end P21481
