import P21481.SectionPushRight
import P21481.CutoffFromRegions
import P21481.CutMass
import P21481.StableSlopeRegions
open TopologicalSpace
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem cutoff_section_push [FiniteDimensional ℝ E] (u : ℕ → E → ℝ)
    (hn : ∀ i z, 0 ≤ u i z) (h0 : ∀ i, u i 0 = 0)
    {C : ℝ} (hb : ∀ i, sectionAt univ (u i) 1 ⊆ closedBall (0:E) C)
    (A : ℕ → ℝ → NonemptyCompacts E) (B : ℝ → NonemptyCompacts E)
    (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t)))
    {W : Submodule ℝ E} {ρ α : Measure E} (h : AngularRepresentation W ρ α)
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {G : E → E} (hg : Measurable G)
    {v : ℝ} (hv : 0 < v) (ht : Tendsto B (𝓝[>] v) (𝓝 (B v)))
    (hu : (μ.restrict (B v : Set E)).map G ≤ ρ.restrict (emptySlopeRegion u v)ᶜ)
    (hl : ∀ w > v, ρ.restrict (fullSlopeRegion u w) ≤ (μ.restrict (B w : Set E)).map G) :
    (∀ f : E → ℝ≥0∞, Measurable f →
      (∫⁻ y in (B v : Set E), f (G y) ∂μ) = cutIntegral α (supportRadius B v) f) ∧
    μ (B v : Set E) = ∫⁻ θ, supportRadius B v θ ∂α := by
  have hm := limit_section_nested u A B ha hA
  obtain ⟨hi,hM⟩ := cutoff_from_region_bounds u hn h0 hb A B ha hA h
    (fun t => (μ.restrict (B t : Set E)).map G) hv hu hl (section_push_right μ hv hm ht hg)
  constructor
  · intro f hf
    rw [← lintegral_map hf hg]
    exact hi f hf
  simpa only [Measure.map_apply hg MeasurableSet.univ,preimage_univ,Measure.restrict_apply
    MeasurableSet.univ,univ_inter] using hM

end P21481
