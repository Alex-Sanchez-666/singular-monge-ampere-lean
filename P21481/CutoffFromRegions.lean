import P21481.CutIntegralRegions
import P21481.CutMass
import P21481.StableSlopeRegions
open TopologicalSpace
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem cutoff_from_region_bounds [FiniteDimensional ℝ E] (u : ℕ → E → ℝ)
    (hn : ∀ i z, 0 ≤ u i z) (h0 : ∀ i, u i 0 = 0)
    {C : ℝ} (hb : ∀ i, sectionAt univ (u i) 1 ⊆ closedBall (0:E) C)
    (A : ℕ → ℝ → NonemptyCompacts E) (B : ℝ → NonemptyCompacts E)
    (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t)))
    {W : Submodule ℝ E} {ρ α : Measure E} (h : AngularRepresentation W ρ α)
    (ν : ℝ → Measure E) {v : ℝ} (hv : 0 < v)
    (hu : ν v ≤ ρ.restrict (emptySlopeRegion u v)ᶜ)
    (hl : ∀ w > v, ρ.restrict (fullSlopeRegion u w) ≤ ν w)
    (ht : ∀ S, MeasurableSet S → Tendsto (fun w => ν w S) (𝓝[>] v) (𝓝 (ν v S))) :
    (∀ f : E → ℝ≥0∞, Measurable f →
      (∫⁻ x, f x ∂ν v) = cutIntegral α (supportRadius B v) f) ∧
    ν v univ = ∫⁻ θ, supportRadius B v θ ∂α := by
  obtain ⟨w,_,hw,hlim⟩ := exists_seq_strictAnti_tendsto v
  have ht' : Tendsto w atTop (𝓝[>] v) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall hw⟩
  have hc (θ : E) (r : ℝ) (hr : 0 < r) := limit_radius_cutoff u hn h0 hb A B ha hA hv hr.le θ
  have hi (f : E → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ x, f x ∂ν v) = cutIntegral α (supportRadius B v) f :=
    cutIntegral_of_regions (D := emptySlopeRegion u v) h (supportRadius B v) (stableRegion_open _).measurableSet
      (fun θ r hr => (hc θ r hr).2.1) hu (fun i => fullSlopeRegion u (w i))
      (fun _ => (stableRegion_open _).measurableSet)
      (fun θ r hr hlt => ht'.eventually ((hc θ r hr).2.2 hlt)) (fun i => ν (w i))
      (fun i => hl _ (hw i)) (fun S hS => (ht S hS).comp ht') hf
  refine ⟨hi,?_⟩
  simpa only [lintegral_one,cutIntegral_one] using hi (fun _ => 1) measurable_const

end P21481
