import Mathlib.MeasureTheory.Group.LIntegral
import P21481.PatchPacking
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]
open scoped ENNReal

theorem weighted_copy_bound (μ : Measure E) [μ.IsAddHaarMeasure]
    {w : E → ℝ≥0∞} (hw : Measurable w) {L B : Set E} (hb : MeasurableSet B)
    (b : E) (c : ℝ≥0∞)
    (h : ∀ p ∈ L, (1/32:ℝ) • p + b ∈ B ∧ c * w p ≤ w ((1/32:ℝ) • p + b)) :
    c * (∫⁻ p in L, w p ∂μ) ≤ ENNReal.ofReal (((1/32:ℝ)^Module.finrank ℝ E)⁻¹) *
      ∫⁻ p in B, w p ∂μ := by
  let f := B.indicator w
  have hf : Measurable f := hw.indicator hb
  have hg : Measurable (fun x => f (x+b)) := hf.comp (measurable_id.add_const b)
  have hs : Measurable (fun x : E => (1/32:ℝ) • x) := measurable_const_smul _
  have hi := lintegral_map (μ := μ) hg hs
  have hp : (0:ℝ) < 1/32 := by norm_num
  rw [μ.map_addHaar_smul hp.ne',lintegral_smul_measure,
    abs_of_pos (inv_pos.mpr (pow_pos hp _)),smul_eq_mul,lintegral_add_right_eq_self] at hi
  rw [← lintegral_indicator hb,hi,← lintegral_const_mul _ hw]
  let A := {p | c * w p ≤ f ((1/32:ℝ) • p + b)}
  have hm : MeasurableSet A := measurableSet_le (measurable_const.mul hw) (hg.comp hs)
  have ha : L ⊆ A := by
    intro p hp'
    change c * w p ≤ B.indicator w _
    rw [indicator_of_mem (h p hp').1]
    exact (h p hp').2
  exact (lintegral_mono_set ha).trans ((setLIntegral_mono' hm
    (fun _ hx => hx : ∀ x ∈ A, c * w x ≤ f ((1/32:ℝ) • x + b))).trans
      (setLIntegral_le_lintegral _ _))

end P21481
