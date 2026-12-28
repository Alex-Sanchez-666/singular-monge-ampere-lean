import P21481.Drop
import P21481.SegmentUpper
import P21481.Harmonic
open MeasureTheory Metric Set Filter
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- Rank zero is single valued. A nontrivial minimum segment would force
an unsummable drop in the nonnegative normalized averages. -/
theorem unit_singleton (μ : Measure E) [μ.IsAddHaarMeasure] {u : E → ℝ}
    (hu : ContinuousOn u (closedBall (0:E) 1)) (hc : ConvexOn ℝ (closedBall (0:E) 1) u)
    (hu0 : u 0 = 0) (hn : ∀ z ∈ closedBall (0:E) 1, 0 ≤ u z)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hma : ∀ s ⊆ ball (0:E) 1, MeasurableSet s →
      ENNReal.ofReal m * singularRadialMeasure μ s ≤ μ (slopeImage (closedBall 0 1) u s) ∧
      μ (slopeImage (closedBall 0 1) u s) ≤ ENNReal.ofReal M * singularRadialMeasure μ s) :
    slopes (closedBall (0:E) 1) u 0 = {0} := by
  ext p
  rw [mem_singleton_iff]
  constructor
  · intro hp
    by_contra hne
    obtain ⟨C,hC,hvol⟩ := segment_upper μ hu hu0 hn hM
      (fun s hs h => (hma s hs h).2) ⟨p,hp,hne⟩
    obtain ⟨c,hc0,hc1⟩ := exists_dyadic_height_bound (div_pos hC hm)
    let F (n : ℕ) := radialAverage μ u ((1/2:ℝ)^n)
    have hF : ∀ n, 0 ≤ F n := by
      intro n
      apply div_nonneg _ (sq_nonneg _)
      exact setIntegral_nonneg measurableSet_closedBall (fun x hx =>
        hn x (closedBall_subset_closedBall
          (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) hx))
    refine harmonic_drop_contradiction hF (show 0 < c/4 by positivity) ?_
    filter_upwards [hc1, eventually_gt_atTop 0] with n h hn0
    let r := (1/2:ℝ)^(n+1)
    let t := c*r/(n:ℝ)
    have hr : 0 < r := by unfold r; positivity
    have he : 2*r = (1/2:ℝ)^n := by unfold r; rw [pow_succ]; ring
    have hr2 : 2*r ≤ 1 := he.le.trans (pow_le_one₀ (by norm_num) (by norm_num))
    have ht : t ∈ Ioc (0:ℝ) 1 := ⟨h.1,h.2.1⟩
    have hv : C*t*Real.log (Real.exp 1/t) ≤ m*(r/2) := by
      rw [mul_comm m, ← div_le_iff₀ hm, mul_div_right_comm, mul_div_right_comm C]
      exact h.2.2
    have hdrop := average_drop μ hu hc hu0 hm (fun s hs h' => (hma s hs h').1)
      hr hr2 ht.1 ((hvol t ht).trans hv)
    rw [he] at hdrop
    refine le_trans (le_of_eq ?_) hdrop
    unfold t
    field_simp
  · rintro rfl z hz
    simpa [hu0] using hn z hz
end P21481
