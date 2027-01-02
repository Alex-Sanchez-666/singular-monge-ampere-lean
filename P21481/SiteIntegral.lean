import P21481.SiteEnvelope
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → E) (w : ι → ℝ)

theorem site_height_bound (v : ι → ℝ) (x : E) :
    siteEnvelope p w x ≤ siteEnvelope p v x + ‖w - v‖ := by
  obtain ⟨i,hi⟩ := site_active p w x
  have h : w i - v i ≤ ‖w - v‖ :=
    (le_abs_self _).trans (norm_le_pi_norm (w - v) i)
  linarith [site_le_envelope p v x i]

theorem site_continuous [FiniteDimensional ℝ E] : Continuous (siteEnvelope p w) := by
  exact continuousOn_univ.mp ((site_convex p w convex_univ).continuousOn isOpen_univ)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] [Nontrivial E]

theorem site_integrable : Integrable (siteEnvelope p w) (rankLaw μ) := by
  have := rankLaw_probability μ
  have hk := (site_continuous p w).continuousOn.integrableOn_compact
    (μ := rankLaw μ) (isCompact_closedBall (0:E) 1)
  unfold IntegrableOn at hk
  rw [rankLaw,Measure.restrict_restrict measurableSet_closedBall,
    inter_eq_self_of_subset_right ball_subset_closedBall] at hk
  exact hk

theorem site_integral_continuous :
    Continuous (fun v => ∫ x, siteEnvelope p v x ∂rankLaw μ) := by
  have := rankLaw_probability μ
  have H (v z : ι → ℝ) :
      (∫ x, siteEnvelope p v x ∂rankLaw μ) ≤ (∫ x, siteEnvelope p z x ∂rankLaw μ) + ‖v - z‖ := by
    have h := integral_mono (site_integrable p v μ)
      ((site_integrable p z μ).add (integrable_const ‖v - z‖)) (site_height_bound p v z)
    simpa only [Pi.add_apply,integral_add (site_integrable p z μ) (integrable_const _),
      integral_const,probReal_univ,one_smul] using h
  apply LipschitzWith.continuous (K := 1)
  intro v z
  rw [ENNReal.coe_one,one_mul,edist_dist,edist_dist]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.dist_eq,dist_eq_norm]
  have h := H z v
  rw [norm_sub_rev] at h
  exact abs_le.mpr ⟨by linarith,by linarith [H v z]⟩

end P21481
