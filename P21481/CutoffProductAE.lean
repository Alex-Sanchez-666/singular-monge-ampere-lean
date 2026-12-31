import P21481.SupportRadiusMeasurable
import P21481.SupportRadiusProduct
import P21481.LimitSupportRatio
import P21481.AngularLoss
import P21481.LimitFunctionalAC
import P21481.ConcaveRightDerivative
import P21481.LimitSupportConcave
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem cutoff_product_ae (u : ℕ → E → ℝ)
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
    (hσ : ∀ i S, MeasurableSet S → σ i S = μ (slopeImage univ (u i) S)) :
    ∀ᵐ θ ∂α, 0 < (supportRadius B v θ).toReal ∧
      v ≤ bodyGain (B v) θ 0 * (supportRadius B v θ).toReal := by
  have hmass := (cutoff_lemma u hn h0 hb A B ha hA h μ hv ht hc σ hs hσ).2.1
  have hconc := limit_support_concave u hn hb A B ha hA
  have hf : (∫⁻ θ, supportRadius B v θ ∂α) ≠ ∞ := by
    rw [← hmass]
    exact (B v).isCompact.measure_lt_top.ne
  filter_upwards [ae_lt_top (supportRadius_measurable B hconc hv) hf] with θ hθ
  exact support_radius_product B θ (hconc θ) hv
    (fun _ hw => limit_support_ratio u hn A B ha hA θ hv hw.le) hθ.ne

end P21481
