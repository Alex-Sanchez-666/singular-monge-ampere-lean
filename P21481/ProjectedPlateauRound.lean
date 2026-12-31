import P21481.ProjectedEquation
import P21481.DyadicRoundSections
import P21481.PlateauScale
import P21481.ScalarRoundLimit
import P21481.ScalarPlateauLimits
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem projected_plateau_round [Nontrivial E] (u : ℕ → E → ℝ)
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
    {a : ℝ} (ha' : 0 < a)
    (alex : AlexandrovExpansion ν) (bl : ScalarBrascampLieb ν) (bm : OpenBrunnMinkowski κ)
    (hβ' : β = ((Module.finrank ℝ E:ℝ)+1)⁻¹) (hd' : 1 < Module.finrank ℝ E)
    (hdiam : diam (bodyImage (a • Q) (B 1) : Set E) = 1)
    (P : ℕ → ℝ → ℝ) (s : ℕ → ℝ)
    (hl : ∀ v > 0, Tendsto (fun i => P i v / s i) atTop (𝓝 (limitFunctional μ α B β γ v)))
    (hdy : ∀ n : ℤ, Tendsto (fun i => P i (2 ^ n) / P i 1) atTop (𝓝 1)) :
    LinearMap.range Q.toLinearMap = ⊤ ∧
      ∀ v > 0, (bodyImage (a • Q) (B v) : Set E) = v ^ β • closedBall 0 (1/2) := by
  let W := LinearMap.range Q.toLinearMap
  have hne : Nontrivial W := Module.finrank_pos_iff.mp (by
    change 0 < Module.finrank ℝ (LinearMap.range Q.toLinearMap)
    rcases hp with ⟨h1,_⟩ | ⟨h2,_⟩ <;> omega)
  obtain ⟨hF,hr⟩ := height_limit u hn h0 hb A B ha hA h μ ht hc σ hs hσ hβ hg hd
  obtain ⟨T,G,w,c,hT,ho,hcG,_,hw,hpos,hz,hroot,hconst,he,_,hp',hfin,hmap,hf,_,hmin,_⟩ :=
    projected_equation u hn h0 hb A B ha hA h μ ht hc σ hs hσ hβ hg hg0 hd hi hp
      hQ hnQ hm ν κ ha'
  let L := T.toLinearMap.comp W.orthogonalProjectionOnto.toLinearMap
  let K : NonemptyCompacts W :=
    ⟨⟨L '' (B 1:Set E),(B 1).isCompact.image L.continuous_of_finiteDimensional⟩,
      (B 1).nonempty.image L⟩
  have hk : Convex ℝ (B 1:Set E) := by
    apply body_limit_convex (hA 1 one_pos)
    intro i
    rw [ha i 1 one_pos]
    exact sectionAt_convex _ _ _
  have hD : (heightDomain B).Nonempty := by
    obtain ⟨x,hx⟩ := hi 1 one_pos
    exact ⟨x,1,one_pos,hx⟩
  exact dyadic_round_sections ν alex bl T B hβ P s _ hl hdy hF hr ho hcG
    (hD.image _) hf hmin he K rfl (hk.linear_image L) hβ' hd' W.finrank_le
    hp' hfin hz hmap hw hpos (fun hlt => hroot hlt bm) hconst Q a hT hdiam rfl

end P21481
