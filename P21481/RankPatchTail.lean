import P21481.RadialBallLower
import P21481.GradientTransport
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem rank_patch_tail (μ : Measure E) [μ.IsAddHaarMeasure] (P : Measure E)
    [IsProbabilityMeasure P] {d : ℝ} (hd : 0 < d) :
    ∃ M > (0:ℝ), ∀ z, ball z d ⊆ ball (0:E) 1 → ∀ q : E → E,
      Measurable q → (∀ y, ‖q y‖ ≤ ‖y‖ + ‖y‖) →
      P.map q {y | M < ‖y‖} < rankLaw μ (ball z d) := by
  obtain ⟨m,hm,hl⟩ := radial_ball_lower μ
  let S (n : ℕ) := {y : E | (n:ℝ) < ‖y‖}
  have ht := tendsto_measure_iInter_atTop (μ := P) (s := S)
    (fun _ => (measurableSet_lt measurable_const measurable_norm).nullMeasurableSet)
    (fun i j h y hy => lt_of_le_of_lt (show (i:ℝ) ≤ (j:ℝ) by exact_mod_cast h) (show (j:ℝ) < ‖y‖ from hy)) ⟨0,measure_ne_top _ _⟩
  have he : (⋂ n, S n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨n,hn⟩ := exists_nat_gt ‖y‖
    exact hn.not_ge (le_of_lt (mem_iInter.mp hy n))
  rw [he,measure_empty] at ht
  have hp : 0 < ENNReal.ofReal m * μ (ball (0:E) d) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hm).ne' (measure_ball_pos μ 0 hd).ne'
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hp)).exists
  refine ⟨2*n+1,by positivity,?_⟩
  intro z hz q hq hle
  rw [Measure.map_apply hq (measurableSet_lt measurable_const measurable_norm),
    rankLaw,Measure.restrict_apply measurableSet_ball,inter_eq_self_of_subset_left hz]
  have hsub : q ⁻¹' {y | 2*(n:ℝ)+1 < ‖y‖} ⊆ S n := by
    intro y hy
    change 2*(n:ℝ)+1 < ‖q y‖ at hy
    change (n:ℝ) < ‖y‖
    linarith [hle y]
  apply ((measure_mono hsub).trans_lt hn).trans_le
  rw [μ.addHaar_ball 0 hd.le,← μ.addHaar_ball z hd.le]
  exact hl _ measurableSet_ball hz
end P21481
