import P21481.LargeCutIntegral
import P21481.HeightExhaustion
import P21481.LargeHeightBall
import P21481.TwoVolumeBounds
import P21481.HeightLimit
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]



theorem uncut_law (μ : Measure E) [μ.IsAddHaarMeasure]
    {W : Submodule ℝ E} {ρ α : Measure E} (h : AngularRepresentation W ρ α)
    {B : ℝ → NonemptyCompacts E}
    (hm : MonotoneOn (fun t => (B t : Set E)) (Ioi 0))
    (hc : ∀ t > 0, Convex ℝ (B t : Set E))
    (F : E → E) (hf : Measurable F) (R : ℝ → E → ℝ≥0∞)
    (hcut : ∀ v > 0, ∀ f : E → ℝ≥0∞, Measurable f →
      (∫⁻ x in (B v : Set E), f (F x) ∂μ) = cutIntegral α (R v) f)
    (hr : ∀ M : ℝ, ∃ v : ℝ, 0 < v ∧ ∀ᵐ θ ∂α, M < (R v θ).toReal) :
    (μ.restrict (heightDomain B)).map F = ρ := by
  have he (S : Set E) (hs : MeasurableSet S) (v : ℝ) (hv : 0 < v)
      (M : ℝ) (hM : ∀ᵐ θ ∂α, M < (R v θ).toReal) :
      ρ (S ∩ ball 0 M) ≤ μ (F ⁻¹' S ∩ (B v : Set E)) ∧
      μ (F ⁻¹' S ∩ (B v : Set E)) ≤ ρ S := by
    have hh := large_cut_integral h (R v) (S.indicator (fun _ => (1:ℝ≥0∞)))
      (measurable_const.indicator hs) M hM
    rw [← hcut v hv _ (measurable_const.indicator hs),
      lintegral_indicator hs,setLIntegral_one,Measure.restrict_apply hs,
      lintegral_indicator hs,setLIntegral_one] at hh
    have hI : (fun x => S.indicator (fun _ => (1:ℝ≥0∞)) (F x)) =
        (F ⁻¹' S).indicator (fun _ => (1:ℝ≥0∞)) := by
      ext x
      by_cases h : F x ∈ S <;> simp [h,Set.mem_preimage]
    rw [hI,lintegral_indicator (hf hs),setLIntegral_one,Measure.restrict_apply (hf hs)] at hh
    exact hh
  apply height_exhaustion μ ρ hm hc F hf
  · intro S hs v hv
    exact (he S hs v hv (-1) (Eventually.of_forall fun θ =>
      (by norm_num : (-1:ℝ) < 0).trans_le ENNReal.toReal_nonneg)).2
  intro S hs M
  obtain ⟨v,hv,hM⟩ := hr M
  exact ⟨v,hv,(he S hs v hv M hM).1⟩

end P21481
