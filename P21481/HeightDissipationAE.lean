import P21481.HeightDissipationRight
import P21481.PositiveAEDerivative
import P21481.HeightLossIntegral
import P21481.LimitFunctionalAC
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem height_dissipation_ae (u : ℕ → E → ℝ)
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
    ∀ᵐ v ∂(volume : Measure ℝ), 0 < v →
      HasDerivAt (limitFunctional μ α B β γ) (dissipationRate μ α B β γ v) v := by
  apply positive_ae_derivative
  · exact fun _ _ ha' hab => limit_functional_ac μ hn h0 hc hb A B ha hA hs h hσ β γ ha' hab
  exact fun v hv => height_dissipation_right u hn h0 hb A B ha hA h μ hv (ht v hv)
    hc σ hs hσ hβ hg hd

end P21481
