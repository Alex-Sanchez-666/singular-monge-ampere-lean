import P21481.HeightMomentBound
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open scoped Pointwise

theorem height_limit (u : ℕ → E → ℝ)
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
    {β γ : ℝ} (hβ : 0 < β) (hg : γ = 1 - β)
    (hd : (1 + 2*(Module.finrank ℝ E : ℝ))*β = 1 + γ) :
    AntitoneOn (limitFunctional μ α B β γ) (Ioi 0) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b →
      (∀ t ∈ Icc a b, limitFunctional μ α B β γ t = limitFunctional μ α B β γ a) →
      a ^ (-β) • (W.orthogonalProjectionOnto '' (B a : Set E)) =
        b ^ (-β) • (W.orthogonalProjectionOnto '' (B b : Set E))) := by
  have hM := height_moment_bound u hn h0 hb A B ha hA h μ ht hc σ hs hσ
  exact ⟨height_antitone_of_moment u hn h0 hb A B ha hA h μ ht hc σ hs hσ hβ hg hd hM,
    fun _ _ => projection_rigidity_of_moment u hn h0 hb A B ha hA h μ ht hc σ hs hσ hβ hg hd hM⟩

end P21481
