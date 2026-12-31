import P21481.SupportGapLe
import P21481.HeightLayerFloor
import P21481.ProjectionRigidityOfMoment
import P21481.RayCutMoment
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def supportGap (B : ℝ → NonemptyCompacts E) (t : ℝ) (y : E) : ℝ≥0∞ :=
  let p := gradient (limitHeight B) y
  ENNReal.ofReal (bodyGain (B t) p 0 - ⟪y,p⟫)

theorem supportGap_measurable (B : ℝ → NonemptyCompacts E) (t : ℝ) :
    Measurable (supportGap B t) := by
  have hg := gradient_measurable (limitHeight B)
  have hi : Measurable (fun y => ⟪y,gradient (limitHeight B) y⟫) :=
    (show Continuous (fun z : E × E => ⟪z.1,z.2⟫) by fun_prop).measurable.comp
      (measurable_id.prodMk hg)
  exact (((bodyGain_rank_continuous _ _).measurable.comp hg).sub hi).ennreal_ofReal

theorem supportGap_layer (μ : Measure E) [μ.IsAddHaarMeasure]
    {B : ℝ → NonemptyCompacts E} (hm : MonotoneOn (fun v => (B v : Set E)) (Ioi 0))
    (hc : ConvexOn ℝ (heightDomain B) (limitHeight B)) {t : ℝ} (ht : 0 < t)
    (hb : Convex ℝ (B t : Set E)) {S : Set E} (hS : MeasurableSet S)
    (hi : S ⊆ (B t : Set E)) {s : ℝ} (hs : ∀ y ∈ S, s = 0 ∨ (0 < s ∧ y ∉ (B s : Set E))) :
    (∫⁻ y in S, supportGap B t y ∂μ) ≤ ENNReal.ofReal (t-s) * μ S := by
  have hd := ae_diff_convex_interior μ hc
  rw [(heightDomain_open B).interior_eq] at hd
  have hf : ∀ᵐ y ∂μ, y ∉ frontier (B t : Set E) := by
    rw [ae_iff]
    simpa using hb.addHaar_frontier μ
  rw [← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hS,ae_restrict_of_ae hd,ae_restrict_of_ae hf] with y hy hd' hf'
  have hy' : y ∈ interior (B t : Set E) := by
    by_contra he
    exact hf' ⟨subset_closure (hi hy),he⟩
  have hyD : y ∈ heightDomain B := ⟨t,ht,hy'⟩
  have hp := gradient_slope (heightDomain_open B) hc hyD (hd' hyD)
  exact ENNReal.ofReal_le_ofReal ((support_gap_le ht hb hy' hp).trans
    (sub_le_sub le_rfl (height_layer_floor B hm ht (hi hy) (hs y hy))))

end P21481
