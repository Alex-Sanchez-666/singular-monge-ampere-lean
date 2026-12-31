import P21481.CutoffSecondMoment
import P21481.SlopeRegionBounds
import P21481.AngularLocallyFinite
open TopologicalSpace
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem cutoff_of_test_limits [FiniteDimensional ℝ E] (u : ℕ → E → ℝ)
    (hn : ∀ i z, 0 ≤ u i z) (h0 : ∀ i, u i 0 = 0)
    {C : ℝ} (hb : ∀ i, sectionAt univ (u i) 1 ⊆ closedBall (0:E) C)
    (A : ℕ → ℝ → NonemptyCompacts E) (B : ℝ → NonemptyCompacts E)
    (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t)))
    {W : Submodule ℝ E} {ρ α : Measure E} (h : AngularRepresentation W ρ α)
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] {G : E → E} (hg : Measurable G)
    {v : ℝ} (hv : 0 < v) (ht : Tendsto B (𝓝[>] v) (𝓝 (B v)))
    (σ : ℕ → Measure E) (τ : ℝ → ℕ → Measure E)
    (hs : CompactTestLimit σ ρ)
    (htτ : ∀ w > 0, CompactTestLimit (τ w) ((μ.restrict (B w : Set E)).map G))
    (hσ : ∀ i S, MeasurableSet S → σ i S = μ (slopeImage univ (u i) S))
    (hτ : ∀ w > 0, ∀ i S, MeasurableSet S →
      τ w i S = μ (slopeImage univ (u i) S ∩ sectionAt univ (u i) w)) :
    (∀ f : E → ℝ≥0∞, Measurable f →
      (∫⁻ y in (B v : Set E), f (G y) ∂μ) = cutIntegral α (supportRadius B v) f) ∧
    μ (B v : Set E) = (∫⁻ θ, supportRadius B v θ ∂α) ∧
    (∫⁻ θ, supportRadius B v θ ^ 2 ∂α) =
      (∫⁻ y in (B v : Set E), ENNReal.ofReal ‖G y‖ ∂μ) * 2 := by
  let : IsLocallyFiniteMeasure ρ := h.locallyFinite
  have hreg (w : ℝ) (hw : 0 < w) :
      (μ.restrict (B w : Set E)).map G ≤ ρ.restrict (emptySlopeRegion u w)ᶜ ∧
      ρ.restrict (fullSlopeRegion u w) ≤ (μ.restrict (B w : Set E)).map G := by
    let : IsFiniteMeasure (μ.restrict (B w : Set E)) :=
      ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
          exact (B w).isCompact.measure_lt_top⟩
    exact slope_region_bounds u w μ hs (htτ w hw) hσ (hτ w hw)
  have hu := (hreg v hv).1
  have hl := fun w (hw : v < w) => (hreg w (hv.trans hw)).2
  obtain ⟨hi,hm⟩ := cutoff_section_push u hn h0 hb A B ha hA h μ hg hv ht hu hl
  exact ⟨hi,hm,cutoff_second_moment u hn h0 hb A B ha hA h μ hg hv ht hu hl⟩

end P21481
