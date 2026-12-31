import P21481.CutIntegralLower
import P21481.CutIntegralUpper
import P21481.EventualRegion
import P21481.CutIntegral
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]

theorem cutIntegral_of_regions {W : Submodule ℝ E} {ρ α ν : Measure E}
    (h : AngularRepresentation W ρ α) (R : E → ℝ≥0∞)
    {D : Set E} (hd : MeasurableSet D)
    (hout : ∀ θ : E, ∀ r : ℝ, 0 < r → R θ < ENNReal.ofReal r → r • θ ∈ D)
    (hu : ν ≤ ρ.restrict Dᶜ)
    (A : ℕ → Set E) (ha : ∀ i, MeasurableSet (A i))
    (hin : ∀ θ : E, ∀ r : ℝ, 0 < r → ENNReal.ofReal r < R θ → ∀ᶠ i in atTop, r • θ ∈ A i)
    (νn : ℕ → Measure E) (hl : ∀ i, ρ.restrict (A i) ≤ νn i)
    (ht : ∀ S, MeasurableSet S → Tendsto (fun i => νn i S) atTop (𝓝 (ν S)))
    {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂ν) = cutIntegral α R f := by
  apply le_antisymm
  · exact (lintegral_mono' hu le_rfl).trans (cutIntegral_upper h R hd hout hf)
  apply le_trans _ (lintegral_mono' (eventualRegion_le νn hl ht) le_rfl)
  have he := cutIntegral_lower h R (fun _ => eventualRegion A)
    (fun _ => eventualRegion_measurable ha)
    (fun θ r hr hi => Eventually.of_forall fun _ => hin θ r hr hi) hf
  simpa only [liminf_const] using he

end P21481
