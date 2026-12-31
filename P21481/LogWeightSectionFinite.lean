import P21481.HomogeneousBallOfSoftPosition
import P21481.SoftPositionTest
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped Pointwise
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem log_weight_section_finite (μ : Measure E) [μ.IsAddHaarMeasure]
    {D : Set E} {w : E → ℝ≥0∞} (ho : IsOpen D) (hne : D.Nonempty)
    (hw : ∀ x ∈ D, 0 < w x ∧ w x ≠ ∞)
    (hc : ConcaveOn ℝ D (fun x => Real.log (w x).toReal))
    (K : NonemptyCompacts E) :
    μ.withDensity w (D ∩ (K:Set E)) ≠ ∞ := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨p,hp⟩ := slopes_nonempty ho hc.neg hx
  let U := fun y => Real.log (w x).toReal - ⟪p,y-x⟫
  obtain ⟨R,hR⟩ := K.isCompact.exists_bound_of_continuousOn
    (show ContinuousOn U (K:Set E) by unfold U; fun_prop)
  have ht : MeasurableSet (D ∩ (K:Set E)) := ho.measurableSet.inter K.isCompact.measurableSet
  rw [withDensity_apply _ ht]
  have hu : (∫⁻ y in D ∩ (K:Set E), w y ∂μ) ≤
      ∫⁻ _ in D ∩ (K:Set E), ENNReal.ofReal (Real.exp R) ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem ht] with y hy
    have hs := hp y hy.1
    have he : Real.log (w y).toReal ≤ U y := by
      simp only [Pi.neg_apply] at hs
      unfold U
      linarith
    have hb := he.trans ((le_abs_self _).trans (hR y hy.2))
    have hy' := ENNReal.toReal_pos (hw y hy.1).1.ne' (hw y hy.1).2
    exact (ENNReal.ofReal_toReal (hw y hy.1).2).symm.le.trans
      (ENNReal.ofReal_le_ofReal ((Real.log_le_iff_le_exp hy').mp hb))
  refine ne_of_lt (hu.trans_lt ?_)
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((measure_mono inter_subset_right).trans_lt K.isCompact.measure_lt_top)

end P21481
