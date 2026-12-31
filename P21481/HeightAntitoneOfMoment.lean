import P21481.HeightDissipationAE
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

def HeightMomentBound (μ α : Measure E) (B : ℝ → NonemptyCompacts E) : Prop :=
  ∀ v > 0, heightMoment B α v ≤ (1 + 2*(Module.finrank ℝ E : ℝ)) * volumePrimitive μ B v

theorem height_antitone_of_moment (u : ℕ → E → ℝ)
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
    (hd : (1 + 2*(Module.finrank ℝ E : ℝ))*β = 1 + γ)
    (hM : HeightMomentBound μ α B) : AntitoneOn (limitFunctional μ α B β γ) (Ioi 0) := by
  apply positive_antitone_of_ae_deriv
  · exact fun _ _ ha' hab => limit_functional_ac μ hn h0 hc hb A B ha hA hs h hσ β γ ha' hab
  filter_upwards [height_dissipation_ae u hn h0 hb A B ha hA h μ ht hc σ hs hσ hβ hg hd]
    with v hder hv
  rw [(hder hv).deriv,dissipationRate]
  have hpos : 0 < 1+γ := by rw [← hd]; positivity
  have hl := (height_loss_integral u hn h0 hb A B ha hA h μ hv (ht v hv) hc σ hs hσ hβ).2.1
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (hM v hv))).trans hl))

end P21481
