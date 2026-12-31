import P21481.SupportGapLayer
import P21481.OldSectionIncrement
import P21481.GapMeshBound
import P21481.VolumePrimitiveIncrement
import P21481.ProjectionRigidityOfMoment
import P21481.RayCutMoment
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def gapMass (μ : Measure E) (B : ℝ → NonemptyCompacts E) (v : ℝ) :=
  ∫⁻ y in (B v : Set E), supportGap B v y ∂μ

theorem gap_mass_step (μ : Measure E) [μ.IsAddHaarMeasure]
    {B : ℝ → NonemptyCompacts E} (hm : MonotoneOn (fun v => (B v : Set E)) (Ioi 0))
    (hc : ConvexOn ℝ (heightDomain B) (limitHeight B)) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (hb : Convex ℝ (B t : Set E))
    (hi : (∫⁻ y in (B s : Set E), ENNReal.ofReal
      (bodyGain (B t) (gradient (limitHeight B) y) 0 -
        bodyGain (B s) (gradient (limitHeight B) y) 0) ∂μ) ≤
      ENNReal.ofReal ((t-s)/2) * μ (B s : Set E)) :
    gapMass μ B t ≤ gapMass μ B s + ENNReal.ofReal ((t-s)/2) * μ (B s : Set E) +
      ENNReal.ofReal (t-s) * μ ((B t : Set E) \ (B s : Set E)) := by
  have ht := hs.trans hst
  have hl := supportGap_layer μ hm hc ht hb
    ((B t).isCompact.measurableSet.diff (B s).isCompact.measurableSet)
    sdiff_subset (s := s) (fun _ hy => Or.inr ⟨hs,hy.2⟩)
  have hsub : (B t : Set E) ⊆ (B s : Set E) ∪ ((B t : Set E) \ (B s : Set E)) := by
    intro x hx
    by_cases h : x ∈ (B s : Set E)
    · exact Or.inl h
    exact Or.inr ⟨hx,h⟩
  refine le_trans ((lintegral_mono_set hsub).trans (lintegral_union_le _ _ _))
    (add_le_add (le_trans ?_ (add_le_add le_rfl hi)) hl)
  unfold gapMass
  rw [← lintegral_add_left (supportGap_measurable B s)]
  apply lintegral_mono
  intro y
  simp only [supportGap]
  refine le_trans (le_of_eq ?_) ENNReal.ofReal_add_le
  congr 1
  ring

end P21481
