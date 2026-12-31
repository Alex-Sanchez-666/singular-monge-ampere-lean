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

theorem height_ratio_of_stationary (u : ℕ → E → ℝ)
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
    (hd : (1 + 2*(Module.finrank ℝ E : ℝ))*β = 1 + γ)
    (hM : heightMoment B α v ≤ (1 + 2*(Module.finrank ℝ E : ℝ)) * volumePrimitive μ B v)
    (hz : ∀ᶠ w in 𝓝[>] v, limitFunctional μ α B β γ w = limitFunctional μ α B β γ v) :
    ∀ᵐ θ ∂α, heightRatio B β v θ = 1 := by
  have hD := height_dissipation_right u hn h0 hb A B ha hA h μ hv ht hc σ hs hσ hβ hg hd
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' (show v ∉ Ioi v by simp)).mp hD
  have hz' : Tendsto (slope (limitFunctional μ α B β γ) v) (𝓝[>] v) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hz] with w hw
    rw [slope_def_field,hw,sub_self,zero_div]
  have he := tendsto_nhds_unique hlim hz'
  have hpos : 0 < 1+γ := by rw [← hd]; positivity
  rw [dissipationRate,mul_eq_zero] at he
  have he' := sub_eq_zero.mp (he.resolve_left (by positivity))
  have hl := (height_loss_integral u hn h0 hb A B ha hA h μ hv ht hc σ hs hσ hβ).2
  apply hl.2.mp
  exact le_antisymm (he'.symm.le.trans (mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg hβ.le hv.le) (sub_nonpos.mpr hM))) hl.1

end P21481
