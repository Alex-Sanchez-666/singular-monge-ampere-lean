import P21481.CommonProjectionZero
import P21481.ClosedSublevelIntegral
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

theorem projected_equation [Nontrivial E] (u : ℕ → E → ℝ)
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
    (hi : ∀ v > 0, (interior (B v : Set E)).Nonempty)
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
      (∀ v > 0, P '' (B v : Set E) =
        {z | (z,v) ∈ closure {p : W × ℝ | p.1 ∈ O ∧ G p.1 ≤ p.2}}) ∧
      (∀ v > 0, μ (B v : Set E) = ∫⁻ z in O ∩ P '' (B v : Set E), w z ∂ν) ∧
      0 < d ∧ d ≠ ∞ ∧ (ν.withDensity w).map (gradient G) = d • singularRadialMeasure ν ∧
      let F := openConjugate O G
      FiniteConjugate O G ∧ ConvexOn ℝ univ F ∧ F 0 = 0 ∧ (∀ x, 0 ≤ F x) ∧
      slopes univ F 0 = {0} ∧ O ⊆ slopeImage univ F univ ∧ slopeImage univ F univ ⊆ closure O ∧
      ∀ S, MeasurableSet S → (∫⁻ z in slopeImage univ F S ∩ O, w z ∂ν) =
        d * singularRadialMeasure ν S := by
  intro W
  obtain ⟨T,hT,hP⟩ := scaled_projection_chart Q hQ ha'
  obtain ⟨G,hG,hf⟩ := projected_height u hn h0 hb A B ha hA h μ ht hc σ hs hσ T
  have hD := limit_height_convex hc h0 ha hA
  obtain ⟨w,hw,hmap,hpos,hzero,hconc,hconst,hvol⟩ :=
    projected_weight_shape μ W T ν κ (limit_section_nested u A B ha hA) hD.1 hf
  have hl := limit_gradient_law u hn h0 hb A B ha hA h μ ht hc σ hs hσ hβ hg hg0 hd (hi 1 one_pos)
  obtain ⟨d,hd',hd'',he⟩ := projected_gradient_law hp hQ hnQ hm ν T ha' hT
    (heightDomain_open B) hD hl hf hG hmap
  have hne : Nontrivial W := Module.finrank_pos_iff.mp (by
    change 0 < Module.finrank ℝ (LinearMap.range Q.toLinearMap)
    rcases hp with ⟨h1,_⟩ | ⟨h2,_⟩ <;> omega)
  have hsT := adjoint_scaled_restriction Q hQ W T a hT
  have hρ := (weighted_gradient_map μ W T ν (heightDomain_open B) hD hf hG hmap).trans hl
  rw [he,hsT] at hρ
  have hnest := limit_section_nested u A B ha hA
  have hB (v : ℝ) (hv : 0 < v) : Convex ℝ (B v : Set E) := by
    apply body_limit_convex (hA v hv)
    intro i
    rw [ha i v hv]
    exact sectionAt_convex _ _ _
  have hz (v : ℝ) (hv : 0 < v) : (0:E) ∈ (B v : Set E) := by
    apply body_limit_mem (hA v hv) (p := fun _ => (0:E)) tendsto_const_nhds
    intro i
    change (0:E) ∈ (A i v : Set E)
    rw [ha i v hv]
    intro z _
    rw [inner_zero_left]
    linarith [hn i z]
  obtain ⟨l,L,hlo,hL,hu,hsmall⟩ := two_volume_bounds u hn h0 hb A B ha hA h μ ht hc σ hs hσ
    hβ hg hg0 hd (hi 1 one_pos)
  obtain ⟨C',hC,hball⟩ := large_height_ball μ hnest hB (hi 1 one_pos) hL hg0 hu
  have hg' : γ < 1 := by linarith
  have hz' := common_projection_zero μ hnest hB hz hD hl hg' hlo hsmall W T hsT ν hd'' hρ
  obtain ⟨hfin,hconv,hmin,hnn,h₁,h₂,h₃,h₄⟩ :=
    projected_conjugate hnest ht hB hi hz W T hf hC hg' hg0 hball ν hw he hG hzero
  have hcont : Continuous (T ∘ W.orthogonalProjectionOnto) :=
    T.toLinearMap.continuous_of_finiteDimensional.comp W.orthogonalProjectionOnto.continuous
  have hsub (v : ℝ) (hv : 0 < v) :=
    projected_sublevel hnest hcont hf hv (ht v hv) (hB v hv) (hi v hv)
  have ho := open_projection W T (heightDomain_open B)
  refine ⟨T,G,w,d,hP,ho,hG,hf,hw,hpos,hzero,hconc,hconst,hsub,?_,hd',hd'',he,
    hfin,hconv,hmin,hnn,h₃.trans hz',h₁,h₂,?_⟩
  · intro v hv
    exact (hvol v hv (ht v hv) (hB v hv)).trans (closed_sublevel_integral ν ho hG hzero
      ((B v).isCompact.image hcont).measurableSet (hsub v hv))
  intro S hS
  rw [← withDensity_apply']
  exact h₄ S hS

end P21481
