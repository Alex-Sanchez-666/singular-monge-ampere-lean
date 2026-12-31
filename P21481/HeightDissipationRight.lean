import P21481.HeightLossExpand
import P21481.BodyMassRight
import P21481.CumulativeRight
import P21481.HeightScalarRight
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

noncomputable def volumePrimitive (μ : Measure E) (B : ℝ → NonemptyCompacts E) (v : ℝ) : ℝ :=
  (∫⁻ w in Ioo 0 v, μ (B w : Set E)).toReal

noncomputable def dissipationRate (μ α : Measure E) (B : ℝ → NonemptyCompacts E)
    (β γ v : ℝ) : ℝ :=
  (1+γ) / v ^ γ / v *
    (β / v * (heightMoment B α v - (1 + 2*(Module.finrank ℝ E : ℝ)) * volumePrimitive μ B v) -
      ∫ θ, heightLoss B β v θ ∂α)

theorem height_dissipation_right (u : ℕ → E → ℝ)
    (hn : ∀ i z, 0 ≤ u i z) (h0 : ∀ i, u i 0 = 0)
    {C : ℝ} (hb : ∀ i, sectionAt univ (u i) 1 ⊆ closedBall (0:E) C)
    (A : ℕ → ℝ → NonemptyCompacts E) (B : ℝ → NonemptyCompacts E)
    (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t)))
    {W : Submodule ℝ E} {ρ α : Measure E} (h : AngularRepresentation W ρ α)
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {v : ℝ} (hv : 0 < v) (ht : Tendsto B (𝓝[>] v) (𝓝 (B v)))
    (hc : ∀ i, ConvexOn ℝ univ (u i))
    (σ : ℕ → Measure E) (hs : CompactTestLimit σ ρ)
    (hσ : ∀ i S, MeasurableSet S → σ i S = μ (slopeImage univ (u i) S))
    {β γ : ℝ} (hβ : 0 < β) (hg : γ = 1 - β)
    (hd : (1 + 2*(Module.finrank ℝ E : ℝ))*β = 1 + γ) :
    HasDerivWithinAt (limitFunctional μ α B β γ) (dissipationRate μ α B β γ v) (Ioi v) v := by
  have hm := limit_section_nested u A B ha hA
  have hi : HasDerivWithinAt (volumePrimitive μ B) (μ.real (B v : Set E)) (Ioi v) v :=
    cumulative_right (F := fun w => μ (B w : Set E))
      (fun _ hx _ hy hxy => measure_mono (hm hx hy hxy))
      (fun w _ => (B w).isCompact.measure_lt_top.ne) hv (body_mass_right μ hv hm ht)
  have hp := (polar_mass_right u hn h0 hb A B ha hA h μ hv ht hc σ hs hσ).2
  have he := height_loss_expand u hn h0 hb A B ha hA h μ hv ht hc σ hs hσ hβ hg
  exact height_scalar_right hv hβ hd hi hp he

end P21481
