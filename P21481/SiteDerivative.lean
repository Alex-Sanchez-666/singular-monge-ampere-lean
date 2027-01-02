import P21481.SiteTilt
import P21481.SiteIntegral
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → E) (w : ι → ℝ)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] [Nontrivial E]

theorem site_integral_derivative (f : E → ℝ) (hf : ∀ y, |f y| ≤ 1) :
    HasDerivAt (fun t => ∫ x, siteEnvelope p (siteTilt p w f t) x ∂rankLaw μ)
      (∫ x, f (gradient (siteEnvelope p w) x) ∂rankLaw μ) 0 := by
  have := rankLaw_probability μ
  let F (t : ℝ) (x : E) :=
    (siteEnvelope p (siteTilt p w f t) x - siteEnvelope p w x) / t
  have H : Tendsto (fun t => ∫ x, F t x ∂rankLaw μ) (𝓝[≠] 0)
      (𝓝 (∫ x, f (gradient (siteEnvelope p w) x) ∂rankLaw μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    · exact Eventually.of_forall fun t =>
        (((site_continuous p _).sub (site_continuous p w)).div_const t).aestronglyMeasurable
    · exact Eventually.of_forall fun t => Eventually.of_forall fun x => site_tilt_bounds p w f hf x t
    · exact integrable_const _
    have hb : ∀ᵐ x ∂rankLaw μ, x ∈ ball (0:E) 1 := ae_restrict_mem measurableSet_ball
    filter_upwards [hb,rank_differentiable_ae μ (site_convex p w (convex_ball _ _))] with x hx hd
    exact site_tilt_limit p w f hx hd
  have hz : siteTilt p w f 0 = w := by ext; simp [siteTilt]
  rw [hasDerivAt_iff_tendsto_slope]
  apply H.congr'
  filter_upwards with t
  simp only [F,integral_div,integral_sub (site_integrable p _ μ) (site_integrable p w μ),
    slope_def_field,hz,sub_zero]

end P21481
