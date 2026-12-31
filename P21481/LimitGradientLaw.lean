import P21481.RadiusLarge
import P21481.UncutLaw
import P21481.LargeHeightBall
import P21481.TwoVolumeBounds
import P21481.HeightLimit
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]



theorem limit_gradient_law (u : ℕ → E → ℝ)
    (hn : ∀ i z, 0 ≤ u i z) (h0 : ∀ i, u i 0 = 0)
    {C : ℝ} (hb : ∀ i, sectionAt univ (u i) 1 ⊆ closedBall (0:E) C)
    (A : ℕ → ℝ → NonemptyCompacts E) (B : ℝ → NonemptyCompacts E)
    (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t)))
    {W : Submodule ℝ E} {ρ α : Measure E} (h : AngularRepresentation W ρ α)
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (ht : ∀ v > 0, Tendsto B (𝓝[>] v) (𝓝 (B v)))
    (hc : ∀ i, ConvexOn ℝ univ (u i))
    (σ : ℕ → Measure E) (hs : CompactTestLimit σ ρ)
    (hσ : ∀ i S, MeasurableSet S → σ i S = μ (slopeImage univ (u i) S))
    {β γ : ℝ} (hβ : 0 < β) (hg : γ = 1 - β) (hg0 : 0 ≤ γ)
    (hd : (1 + 2*(Module.finrank ℝ E : ℝ))*β = 1 + γ)
    (hi : (interior (B 1 : Set E)).Nonempty) :
    (μ.restrict (heightDomain B)).map (gradient (limitHeight B)) = ρ := by
  have hm := limit_section_nested u A B ha hA
  have hB (t : ℝ) (ht' : 0 < t) : Convex ℝ (B t : Set E) := by
    apply body_limit_convex (hA t ht')
    intro i
    rw [ha i t ht']
    exact sectionAt_convex _ _ _
  obtain ⟨_,L,_,hL,hb',_⟩ := two_volume_bounds u hn h0 hb A B ha hA h μ ht hc σ hs hσ
    hβ hg hg0 hd hi
  obtain ⟨C',hC,hball⟩ := large_height_ball μ hm hB hi hL hg0 hb'
  refine uncut_law μ h hm hB _ (gradient_measurable _) (supportRadius B)
    (fun v hv => (cutoff_lemma u hn h0 hb A B ha hA h μ hv (ht v hv) hc σ hs hσ).1) ?_
  intro M
  obtain ⟨v,hv,hr⟩ := radius_large hC (by linarith : γ < 1) hball M
  have hv' := zero_lt_one.trans_le hv
  refine ⟨v,hv',?_⟩
  filter_upwards [angular_unit_ae h,
    cutoff_product_ae u hn h0 hb A B ha hA h μ hv' (ht v hv') hc σ hs hσ] with θ hθ hp
  exact hr θ hθ hp.2

end P21481
