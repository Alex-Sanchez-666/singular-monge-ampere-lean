import P21481.ConvexFiberLe
import P21481.CutMemAE
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem limit_height_fiber (u : ℕ → E → ℝ)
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
    {x y : E} (hx : x ∈ heightDomain B) (hy : y ∈ heightDomain B)
    (he : W.orthogonalProjectionOnto x = W.orthogonalProjectionOnto y) :
    limitHeight B x = limitHeight B y := by
  have hm := limit_section_nested u A B ha hA
  have hg (n : ℕ) : ∀ᵐ z ∂μ, z ∈ (B (n+1) : Set E) → gradient (limitHeight B) z ∈ W := by
    have hv : 0 < (n:ℝ)+1 := by positivity
    obtain ⟨hcut,_⟩ := cutoff_lemma u hn h0 hb A B ha hA h μ hv (ht _ hv) hc σ hs hσ
    exact (ae_restrict_iff' (B _).isCompact.measurableSet).mp
      (cut_mem_ae μ h _ _ (gradient_measurable _) _ hcut)
  have ha' : ∀ᵐ z ∂μ, z ∈ heightDomain B → gradient (limitHeight B) z ∈ W := by
    filter_upwards [ae_all_iff.mpr hg] with z hz hmem
    obtain ⟨v,hv,hz'⟩ := hmem
    obtain ⟨n,hn'⟩ := exists_nat_gt v
    have hh : v < (n:ℝ)+1 := by linarith
    exact hz n (hm hv (hv.trans hh) hh.le (interior_subset hz'))
  have hconv := limit_height_convex hc h0 ha hA
  exact le_antisymm (convex_fiber_le μ (heightDomain_open B) hconv W ha' hx hy he)
    (convex_fiber_le μ (heightDomain_open B) hconv W ha' hy hx he.symm)

end P21481
