import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem depth_volume_le (μ : Measure E) [μ.IsAddHaarMeasure] {B : ℝ → NonemptyCompacts E}
    (hm : MonotoneOn (fun v => (B v : Set E)) (Ioi 0))
    {v : ℝ} (hv : 0 < v) (hf : Measurable (sectionDepth (interior (B v : Set E)) (limitHeight B) v))
    (hb : ∀ x, sectionDepth (interior (B v : Set E)) (limitHeight B) v x ≤ v) :
    (∫⁻ x, ENNReal.ofReal (sectionDepth (interior (B v : Set E)) (limitHeight B) v x) ∂μ) ≤
      ∫⁻ w in Ioo 0 v, μ (B w : Set E) := by
  let F := sectionDepth (interior (B v : Set E)) (limitHeight B) v
  let G := fun x => {w : ℝ | v - F x < w}.indicator (fun _ => (1 : ℝ≥0∞))
  have he (x : E) : (∫⁻ w in Ioo 0 v, G x w) = ENNReal.ofReal (F x) := by
    change (∫⁻ w in Ioo 0 v, (Ioi (v - F x)).indicator (fun _ => (1 : ℝ≥0∞)) w) = _
    have hs : Ioi (v-F x) ∩ Ioo 0 v = Ioo (v-F x) v := by
      ext w
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(sub_nonneg.mpr (hb x)).trans_lt h.1,h.2⟩⟩
    rw [lintegral_indicator measurableSet_Ioi,setLIntegral_one,Measure.restrict_apply measurableSet_Ioi,
      hs,Real.volume_Ioo,sub_sub_cancel]
  have hg : Measurable (Function.uncurry G) := by
    have hs : MeasurableSet {p : E × ℝ | v - F p.1 < p.2} :=
      measurableSet_lt (measurable_const.sub (hf.comp measurable_fst)) measurable_snd
    exact measurable_const.indicator hs
  change (∫⁻ x, ENNReal.ofReal (F x) ∂μ) ≤ _
  simp_rw [← he]
  rw [lintegral_lintegral_swap hg.aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
  rw [← setLIntegral_one,← lintegral_indicator (B w).isCompact.measurableSet]
  apply lintegral_mono
  intro x
  by_cases h : v - F x < w
  · have hx : x ∈ interior (B v : Set E) := by
      by_contra hn
      simp only [F,sectionDepth,indicator_of_notMem hn,sub_zero] at h
      exact hw.2.not_ge h.le
    have hx' : x ∈ (B w : Set E) := by
      by_contra hn
      have hu := height_layer_floor B hm hv (interior_subset hx) (Or.inr ⟨hw.1,hn⟩)
      simp only [F,sectionDepth,indicator_of_mem hx,sub_sub_cancel] at h
      exact hu.not_gt h
    simp [G,h,hx']
  simp [G,h]

end P21481
