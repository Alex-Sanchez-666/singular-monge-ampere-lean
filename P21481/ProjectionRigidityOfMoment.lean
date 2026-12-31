import P21481.AngularPowerRatio
import P21481.ScaledProjectionSubset
import P21481.HeightAntitoneOfMoment
import P21481.HeightRatioOfStationary
import Mathlib.Analysis.Calculus.MeanValue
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

open scoped Pointwise

theorem projection_rigidity_of_moment (u : ℕ → E → ℝ)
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
    (hM : HeightMomentBound μ α B) {a b : ℝ} (ha₀ : 0 < a) (hab : a ≤ b)
    (hconst : ∀ t ∈ Icc a b, limitFunctional μ α B β γ t = limitFunctional μ α B β γ a) :
    a ^ (-β) • (W.orthogonalProjectionOnto '' (B a : Set E)) =
      b ^ (-β) • (W.orthogonalProjectionOnto '' (B b : Set E)) := by
  have hp (v : ℝ) (hv : v ∈ Ico a b) : ∀ᵐ θ ∂α,
      0 < (supportRadius B v θ).toReal ∧ heightRatio B β v θ = 1 := by
    have hv' := ha₀.trans_le hv.1
    have hz : ∀ᶠ w in 𝓝[>] v, limitFunctional μ α B β γ w = limitFunctional μ α B β γ v := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hv.2)]
        with w hw hw'
      exact (hconst w ⟨hv.1.trans (le_of_lt hw),le_of_lt hw'⟩).trans
        (hconst v ⟨hv.1,hv.2.le⟩).symm
    have hr := height_ratio_of_stationary u hn h0 hb A B ha hA h μ hv' (ht v hv')
      hc σ hs hσ hβ hg hd (hM v hv') hz
    have hq := cutoff_product_ae u hn h0 hb A B ha hA h μ hv' (ht v hv') hc σ hs hσ
    exact (hq.and hr).mono fun _ hh => ⟨hh.1.1,hh.2⟩
  have he {θ : E} (hw : θ ∈ W) (hu : ‖θ‖ = 1) := angular_power_ratio h B (limit_support_concave u hn hb A B ha hA) ha₀ hab hp hw hu
  have hconv (v : ℝ) (hv : 0 < v) : Convex ℝ (B v : Set E) := by
    apply body_limit_convex (hA v hv)
    intro i
    rw [ha i v hv]
    exact sectionAt_convex _ _ _
  have hb₀ := ha₀.trans_le hab
  rw [Real.rpow_neg ha₀.le,Real.rpow_neg hb₀.le]
  exact Set.Subset.antisymm
    (scaled_projection_subset W (B a) (B b) (hconv b hb₀) (Real.rpow_pos_of_pos ha₀ β)
      (fun θ hw hn' => (he hw hn').symm.le))
    (scaled_projection_subset W (B b) (B a) (hconv a ha₀) (Real.rpow_pos_of_pos hb₀ β)
      (fun θ hw hn' => (he hw hn').le))

end P21481
