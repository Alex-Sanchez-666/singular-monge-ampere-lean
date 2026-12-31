import P21481.PolarMassRight
import P21481.AngularLossExpand
import P21481.HeightLossIntegral
import P21481.LimitFunctionalAC
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def heightMoment (B : ℝ → NonemptyCompacts E) (α : Measure E) (v : ℝ) : ℝ :=
  ∫ θ, bodyGain (B v) θ 0 * (supportRadius B v θ).toReal ^ 2 ∂α

theorem height_loss_expand (u : ℕ → E → ℝ)
    (hn : ∀ i z, 0 ≤ u i z) (h0 : ∀ i, u i 0 = 0)
    {C : ℝ} (hb : ∀ i, sectionAt univ (u i) 1 ⊆ closedBall (0:E) C)
    (A : ℕ → ℝ → NonemptyCompacts E) (B : ℝ → NonemptyCompacts E)
    (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t)))
    {W : Submodule ℝ E} {ρ α : Measure E} (h : AngularRepresentation W ρ α)
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {v : ℝ} (hv : 0 < v) (ht : Tendsto B (𝓝[>] v) (𝓝 (B v)))
    (hc : ∀ i, ConvexOn ℝ univ (u i))
    (σ : ℕ → Measure E) (hs : CompactTestLimit σ ρ)
    (hσ : ∀ i S, MeasurableSet S → σ i S = μ (slopeImage univ (u i) S))
    {β γ : ℝ} (hβ : 0 < β) (hg : γ = 1 - β) :
    (∫ θ, heightLoss B β v θ ∂α) = β / v * heightMoment B α v - μ.real (B v : Set E) +
      γ / β ^ 2 * (polarMass α B v).toReal - v / β ^ 2 * (∫ θ, polarSpeed B v θ ∂α) := by
  obtain ⟨_,hmass,h2,hf⟩ := cutoff_lemma u hn h0 hb A B ha hA h μ hv ht hc σ hs hσ
  have hm := supportRadius_measurable B (limit_support_concave u hn hb A B ha hA) hv
  have hr := (show (∫⁻ θ, supportRadius B v θ ∂α) ≠ ∞ by
    rw [← hmass]; exact (B v).isCompact.measure_lt_top.ne)
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hr
  have hw := (weighted_radius_integrable h (B v) hm (h2.trans_lt hf).ne).const_mul (β/v)
  obtain ⟨hP,hPe⟩ := polarRay_integral α B
    ((polar_mass_mono_finite μ hn h0 hc hb A B ha hA hs h hσ).2 v hv)
  have hp := hP.const_mul (γ / β ^ 2)
  have hd := (polar_mass_right u hn h0 hb A B ha hA h μ hv ht hc σ hs hσ).1.const_mul (v / β ^ 2)
  have he : (∫ θ, (supportRadius B v θ).toReal ∂α) = μ.real (B v : Set E) := by
    rw [integral_toReal hm.aemeasurable (ae_lt_top hm hr),measureReal_def,hmass]
  rw [heightMoment,← he,← hPe,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_sub hw hi,← integral_add (hw.sub' hi) hp]
  have hsum := (hw.sub' hi).add hp
  change Integrable (fun θ => β / v * (bodyGain (B v) θ 0 * (supportRadius B v θ).toReal ^ 2) -
    (supportRadius B v θ).toReal + γ / β ^ 2 * polarRay B v θ) α at hsum
  rw [← integral_sub hsum hd]
  apply integral_congr_ae
  filter_upwards [cutoff_product_ae u hn h0 hb A B ha hA h μ hv ht hc σ hs hσ] with θ hθ
  have hH := pos_of_mul_pos_left (hv.trans_le hθ.2) hθ.1.le
  simp only [polarRay_eq B hv hH,heightLoss,heightRatio,polarSpeed]
  exact angular_loss_expand hβ hg hH hθ.1 hv

end P21481
