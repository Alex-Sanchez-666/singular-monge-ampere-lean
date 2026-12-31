import P21481.RadialMassBound
import P21481.HeightMomentCut
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem height_moment_bound (u : ℕ → E → ℝ)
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
    : HeightMomentBound μ α B := by
  intro v hv
  have hz (w : ℝ) (hw : 0 < w) : (0:E) ∈ (B w : Set E) := by
    apply body_limit_mem (hA w hw) (p := fun _ => (0:E)) tendsto_const_nhds
    intro i
    change (0:E) ∈ (A i w : Set E)
    rw [ha i w hw]
    intro z _
    rw [inner_zero_left]
    linarith [hn i z]
  have hB (t : ℝ) (ht' : 0 < t) : Convex ℝ (B t : Set E) := by
    apply body_limit_convex (hA t ht')
    intro i
    rw [ha i t ht']
    exact sectionAt_convex _ _ _
  obtain ⟨hr,hr'⟩ := radial_mass_bound μ (limit_section_nested u A B ha hA)
    (limit_height_convex hc h0 ha hA) hB hz hv
  obtain ⟨hg,hg'⟩ := gap_mass_bound u hn h0 hb A B ha hA h μ ht hc σ hs hσ hv
  obtain ⟨hcut,hmass,_⟩ := cutoff_lemma u hn h0 hb A B ha hA h μ hv (ht v hv) hc σ hs hσ
  have hm := supportRadius_measurable B (limit_support_concave u hn hb A B ha hA) hv
  have he := height_moment_cut B α (hz v hv) hm (by
    rw [← hmass]; exact (B v).isCompact.measure_lt_top.ne)
  rw [← hcut _ (bodyGain_rank_continuous (B v) 0).measurable.ennreal_ofReal] at he
  have hi : heightMoment B α v / 2 ≤ (gapMass μ B v + radialMass μ B v).toReal := by
    rw [he]
    apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hg,hr⟩)
    rw [gapMass,radialMass,← lintegral_add_left (supportGap_measurable B v)]
    apply lintegral_mono
    intro y
    simp only [supportGap]
    refine le_trans (le_of_eq ?_) ENNReal.ofReal_add_le
    congr 1
    ring
  rw [ENNReal.toReal_add hg hr] at hi
  linarith

end P21481
