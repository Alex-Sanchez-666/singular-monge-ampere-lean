import P21481.EntireSectionVariation
import P21481.CutoffAeGradient
import P21481.LimitHeightGradientAE
import P21481.CutoffInverseLimits
import P21481.MovingSectionMoment
import P21481.MovingSectionTestLimit
open TopologicalSpace
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The cutoff identity, its total mass and a uniform second moment at every positive height. -/
theorem cutoff_lemma [FiniteDimensional ℝ E] (u : ℕ → E → ℝ)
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
    (∀ f : E → ℝ≥0∞, Measurable f →
      (∫⁻ y in (B v : Set E), f (gradient (limitHeight B) y) ∂μ) =
        cutIntegral α (supportRadius B v) f) ∧
    μ (B v : Set E) = (∫⁻ θ, supportRadius B v θ ∂α) ∧
    (∫⁻ θ, supportRadius B v θ ^ 2 ∂α) ≤ chordBound μ (max 1 v * C) v * 2 ∧
    chordBound μ (max 1 v * C) v * 2 < ∞ := by
  have hlim (w : ℝ) (hw : 0 < w) := limit_height_gradient_ae μ hc h0 ha hA hw
  have hm (i : ℕ) :
      (∫⁻ y in (A i v : Set E), ENNReal.ofReal ‖gradient (entireDual (u i)) y‖ ∂μ) ≤
        chordBound μ (max 1 v * C) v := by
    rw [ha i v hv]
    exact entire_section_variation μ (h0 i) hv
      (section_height_bound (fun z _ => hn i z) (hb i) hv)
  obtain ⟨hi,hmass,hbnd⟩ := cutoff_of_ae_gradient_limit u hn h0 hb A B ha hA h μ
    (gradient_measurable (limitHeight B)) hv ht hc σ hs hσ hlim hm
  exact ⟨hi,hmass,hbnd,ENNReal.mul_lt_top (chordBound_lt_top μ _ _) (by norm_num)⟩

end P21481
