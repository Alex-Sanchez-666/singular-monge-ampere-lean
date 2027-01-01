import P21481.LogWeightSectionFinite
import P21481.ProjectedWeightLogConcave
import P21481.ConeReflection
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped ENNReal
open TopologicalSpace
variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem projected_domain_unbounded (μ : Measure E) [μ.IsAddHaarMeasure]
    {O : Set E} (ho : IsOpen O) (hne : O.Nonempty)
    {w : E → ℝ≥0∞} (hw : ∀ x ∈ O, 0 < w x ∧ w x ≠ ∞)
    (hc : ConcaveOn ℝ O (fun x => Real.log (w x).toReal))
    {d : ℝ≥0∞} (hd : 0 < d) (hd' : d ≠ ∞)
    {F : E → ℝ} (hmass : ∀ A, MeasurableSet A →
      (∫⁻ z in slopeImage univ F A ∩ O, w z ∂μ) = d * singularRadialMeasure μ A) :
    ¬ Bornology.IsBounded O := by
  intro hb
  let K : NonemptyCompacts E := ⟨⟨closure O,hb.isCompact_closure⟩,hne.closure⟩
  have hf := log_weight_section_finite μ ho hne hw hc K
  have he : O ∩ (K:Set E) = O := inter_eq_self_of_subset_left subset_closure
  rw [he,withDensity_apply _ ho.measurableSet] at hf
  let I := ∫⁻ x in O, w x ∂μ
  have hp := ENNReal.toReal_pos hd.ne' hd'
  obtain ⟨r,hr⟩ := exists_gt (I.toReal / d.toReal)
  have hr0 := (div_nonneg ENNReal.toReal_nonneg hp.le).trans_lt hr
  have hu : d * ENNReal.ofReal r ≤ I := by
    rw [← singularRadialMeasure_ball μ hr0,← hmass _ measurableSet_ball]
    exact lintegral_mono_set inter_subset_right
  have hi : (d * ENNReal.ofReal r).toReal ≤ I.toReal := ENNReal.toReal_mono hf hu
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hr0.le] at hi
  linarith [(div_lt_iff₀ hp).mp hr]

end P21481
