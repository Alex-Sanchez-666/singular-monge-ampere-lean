import P21481.PolarRayRight
import P21481.IntegralRightDerivative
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

theorem polar_mass_right (u : ℕ → E → ℝ)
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
    (hσ : ∀ i S, MeasurableSet S → σ i S = μ (slopeImage univ (u i) S)) :
    Integrable (polarSpeed B v) α ∧
    HasDerivWithinAt (fun t => (polarMass α B t).toReal)
      (∫ θ, polarSpeed B v θ ∂α) (Ioi v) v := by
  have hp := cutoff_product_ae u hn h0 hb A B ha hA h μ hv ht hc σ hs hσ
  have hconc := limit_support_concave u hn hb A B ha hA
  have hm := limit_support_mono u A B ha hA
  have hf := (polar_mass_mono_finite μ hn h0 hc hb A B ha hA hs h hσ).2
  have hi (t : ℝ) (ht' : v ≤ t) := polarRay_integral α B (hf t (hv.trans_le ht'))
  have hd : ∀ᵐ θ ∂α, HasDerivWithinAt (fun t => polarRay B t θ) (polarSpeed B v θ)
      (Ioi v) v ∧ ∀ t > v, ‖slope (fun w => polarRay B w θ) v t‖ ≤ polarRay B v θ / v := by
    filter_upwards [hp] with θ hθ
    exact polarRay_right B θ hv (hconc θ) (hm θ)
      (fun _ hw => limit_support_ratio u hn A B ha hA θ hv hw.le) hθ.1 hθ.2
  have hg := (hi v le_rfl).1.div_const v
  constructor
  · have hR := (supportRadius_measurable B hconc hv).ennreal_toReal
    have hH := (bodyGain_rank_continuous (B v) 0).measurable
    have hs' : Measurable (polarSpeed B v) := by
      unfold polarSpeed
      exact (hH.sub (measurable_const.mul hR.inv)).div (hH.pow_const 2)
    refine hg.mono' hs'.aestronglyMeasurable ?_
    filter_upwards [hd] with θ hθ
    have hlim := (hasDerivWithinAt_iff_tendsto_slope' (show v ∉ Ioi v by simp)).mp hθ.1
    apply le_of_tendsto hlim.norm
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact hθ.2 t ht'
  have H := integral_right_derivative α (polarRay B) (polarSpeed B v)
    (fun θ => polarRay B v θ / v) (fun t ht' => (hi t ht').1) hg
    (fun t ht' => hd.mono fun _ hh => hh.2 t ht') (hd.mono fun _ hh => hh.1)
  exact H.congr (fun t ht' => (hi t (le_of_lt ht')).2.symm) (hi v le_rfl).2.symm

end P21481
