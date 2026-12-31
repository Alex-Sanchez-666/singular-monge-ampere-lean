import P21481.ScaledProjectionChart
import P21481.ProjectedGradientLaw
import P21481.LimitGradientLaw
import P21481.ProjectedWeightShape
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open scoped InnerProductSpace

theorem fiber_push [Nontrivial E] (u : ℕ → E → ℝ)
    (hn : ∀ i z, 0 ≤ u i z) (h0 : ∀ i, u i 0 = 0)
    {C : ℝ} (hb : ∀ i, sectionAt univ (u i) 1 ⊆ closedBall (0:E) C)
    (A : ℕ → ℝ → NonemptyCompacts E) (B : ℝ → NonemptyCompacts E)
    (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t)))
    {Q : E →L[ℝ] E} {ρ α : Measure E} (h : AngularRepresentation (LinearMap.range Q.toLinearMap) ρ α)
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (ht : ∀ v > 0, Tendsto B (𝓝[>] v) (𝓝 (B v)))
    (hc : ∀ i, ConvexOn ℝ univ (u i))
    (σ : ℕ → Measure E) (hs : CompactTestLimit σ ρ)
    (hσ : ∀ i S, MeasurableSet S → σ i S = μ (slopeImage univ (u i) S))
    {β γ : ℝ} (hβ : 0 < β) (hg : γ = 1 - β) (hg0 : 0 ≤ γ)
    (hd : (1 + 2*(Module.finrank ℝ E : ℝ))*β = 1 + γ)
    (hi : (interior (B 1 : Set E)).Nonempty)
    {m : ℝ} (hp : ProjectedViewLaw μ Q m ρ)
    (hQ : LinearMap.adjoint Q.toLinearMap = Q.toLinearMap) (hnQ : ‖Q‖ = 1) (hm : 0 < m)
    (ν : Measure (LinearMap.range Q.toLinearMap)) [ν.IsAddHaarMeasure]
    (κ : Measure (LinearMap.range Q.toLinearMap)ᗮ) [κ.IsAddHaarMeasure]
    {a : ℝ} (ha' : 0 < a) :
    let W := LinearMap.range Q.toLinearMap
    ∃ (T : W ≃ₗ[ℝ] W) (G : W → ℝ) (w : W → ℝ≥0∞) (d : ℝ≥0∞),
      let P := T ∘ W.orthogonalProjectionOnto
      let O := P '' heightDomain B
      (∀ x, (P x : E) = a • Q x) ∧ IsOpen O ∧ ConvexOn ℝ O G ∧
      (∀ y ∈ heightDomain B, limitHeight B y = G (P y)) ∧
      Measurable w ∧ (∀ z ∈ O, 0 < w z ∧ w z ≠ ∞) ∧ (∀ z ∉ O, w z = 0) ∧
      (Module.finrank ℝ W < Module.finrank ℝ E → OpenBrunnMinkowski κ →
        ConcaveOn ℝ O (fun z => (w z).toReal ^ ((Module.finrank ℝ E - Module.finrank ℝ W : ℕ) : ℝ)⁻¹)) ∧
      (Module.finrank ℝ W = Module.finrank ℝ E → ∃ r, ∀ z ∈ O, w z = r) ∧
      (∀ v > 0, μ (B v : Set E) = ∫⁻ z, {z | G z ≤ v}.indicator w z ∂ν) ∧
      0 < d ∧ d ≠ ∞ ∧ (ν.withDensity w).map (gradient G) = d • singularRadialMeasure ν := by
  intro W
  obtain ⟨T,hT,hP⟩ := scaled_projection_chart Q hQ ha'
  obtain ⟨G,hG,hf⟩ := projected_height u hn h0 hb A B ha hA h μ ht hc σ hs hσ T
  have hD := limit_height_convex hc h0 ha hA
  obtain ⟨w,hw,hmap,hpos,hzero,hconc,hconst,hvol⟩ :=
    projected_weight_shape μ W T ν κ (limit_section_nested u A B ha hA) hD.1 hf
  have hl := limit_gradient_law u hn h0 hb A B ha hA h μ ht hc σ hs hσ hβ hg hg0 hd hi
  obtain ⟨d,hd',hd'',he⟩ := projected_gradient_law hp hQ hnQ hm ν T ha' hT
    (heightDomain_open B) hD hl hf hG hmap
  refine ⟨T,G,w,d,hP,open_projection W T (heightDomain_open B),hG,hf,hw,hpos,hzero,
    hconc,hconst,?_,hd',hd'',he⟩
  intro v hv
  apply hvol v hv (ht v hv)
  apply body_limit_convex (hA v hv)
  intro i
  rw [ha i v hv]
  exact sectionAt_convex _ _ _

end P21481
