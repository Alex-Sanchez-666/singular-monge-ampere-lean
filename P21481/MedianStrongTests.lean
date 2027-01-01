import P21481.MedianPairError
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

omit [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem median_strong_tests [μ.Regular] [IsLocallyFiniteMeasure μ]
    {ι : Type*} {l : Filter ι} {q : ι → E → ℝ} {C : ℝ} (hc : 0 < C)
    (hb : ∀ K : Set E, IsCompact K → ∀ᶠ i in l,
      AEMeasurable (q i) μ ∧ ∀ᵐ x ∂μ, x ∈ K → ‖q i x‖ ≤ C)
    (ht : ∀ R > (0:ℝ), Tendsto (fun i => ∫ x in ball (0:E) R, ‖q i x‖ ∂μ) l (𝓝 0))
    {f : E → ℝ} (hf : Integrable f μ) (hk : HasCompactSupport f) :
    Tendsto (fun i => ∫ x, q i x * f x ∂μ) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g,hg,he,hg',hi⟩ := hf.exists_hasCompactSupport_integral_sub_le
    (show 0 < ε/(2*C) by positivity)
  obtain ⟨M,hM,hm⟩ := hg.isCompact.isBounded.exists_pos_norm_le
  obtain ⟨B,hB⟩ := hg.isCompact.exists_bound_of_continuousOn hg'.continuousOn
  let A := |B|
  have ha (x : E) (hx : x ∈ tsupport g) := (hB x hx).trans (le_abs_self _)
  let R := M+1
  have hr : 0 < R := by unfold R; positivity
  have hl := (ht R hr).mul_const A
  rw [zero_mul] at hl
  filter_upwards [hb _ (hk.isCompact.union hg.isCompact),hb _ (isCompact_closedBall (0:E) R),
    hl.eventually (gt_mem_nhds (half_pos hε))] with i h h1 h2
  have h3 := (median_pair_error h.1 hf hi h.2).trans (mul_le_mul_of_nonneg_left he hc.le)
  rw [show C*(ε/(2*C)) = ε/2 by field_simp] at h3
  have h4 : IntegrableOn (q i) (ball (0:E) R) μ := by
    apply IntegrableOn.of_bound measure_ball_lt_top h1.1.aestronglyMeasurable.restrict C
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae h1.2] with x hx hh
    exact hh (ball_subset_closedBall hx)
  have h5 : ‖∫ x, q i x * g x ∂μ‖ < ε/2 := by
    have hz (x : E) (hx : x ∉ ball (0:E) R) : q i x*g x = 0 := by
      by_cases hy : g x = 0
      · simp [hy]
      exact (hx (mem_ball_zero_iff.mpr ((hm x (subset_closure hy)).trans_lt
        (show M < R by unfold R; linarith)))).elim
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    refine lt_of_le_of_lt (norm_integral_le_of_norm_le (h4.norm.mul_const A) ?_) ?_
    · refine Eventually.of_forall fun x => ?_
      by_cases hy : g x = 0
      · simp only [hy,mul_zero,norm_zero]; unfold A; positivity
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ha x (subset_closure hy)) (norm_nonneg _)
    rw [integral_mul_const]
    exact h2
  rw [dist_zero_right]
  exact (norm_le_norm_sub_add _ (∫ x, q i x * g x ∂μ)).trans_lt (by linarith)
end P21481
