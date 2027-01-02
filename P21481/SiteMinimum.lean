import P21481.SiteClip
import P21481.SiteIntegral
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι] [Nonempty ι] (p : ι → E) (w : ι → ℝ)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] [Nontrivial E] (a : ι → ℝ)

noncomputable def siteCost (v : ι → ℝ) : ℝ :=
  (∫ x, siteEnvelope p v x ∂rankLaw μ) - ∑ i, a i * v i

theorem site_minimum (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1) :
    ∃ v, ∀ z, siteCost p μ a v ≤ siteCost p μ a z := by
  have := rankLaw_probability μ
  have hc : Continuous (siteCost p μ a) :=
    (site_integral_continuous p μ).sub (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_apply i))
  have hn : (Icc (fun _ : ι => -2 * ‖p‖) (fun _ => 0)).Nonempty :=
    nonempty_Icc.mpr (fun _ => by nlinarith [norm_nonneg p])
  obtain ⟨v,_,hv⟩ := isCompact_Icc.exists_isMinOn hn hc.continuousOn
  refine ⟨v,fun z => ?_⟩
  obtain ⟨u,c,hu,he,hf⟩ := site_clip p z
  apply (hv hu).trans
  have ht : (∫ x, siteEnvelope p u x ∂rankLaw μ) =
      (∫ x, siteEnvelope p z x ∂rankLaw μ) - c := by
    have hb : ∀ᵐ x ∂rankLaw μ, x ∈ ball (0:E) 1 := ae_restrict_mem measurableSet_ball
    rw [integral_congr_ae (show siteEnvelope p u =ᵐ[rankLaw μ]
      fun x => siteEnvelope p z x - c from hb.mono hf),
      integral_sub (site_integrable p z μ) (integrable_const c),
      integral_const,probReal_univ,one_smul]
  have hl : ∑ i, a i * (z i - c) ≤ ∑ i, a i * u i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i) (ha i)
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul] at hl
  unfold siteCost
  linarith

end P21481
