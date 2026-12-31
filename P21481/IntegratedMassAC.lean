import P21481.ACOrderedBound
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import P21481.LimitSupportMono
import P21481.NestedLimitSections
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem integrated_mass_ac (μ : Measure E) [μ.IsAddHaarMeasure]
    (B : ℝ → NonemptyCompacts E) (hm : MonotoneOn (fun w => (B w : Set E)) (Ioi 0))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval
      (fun v => (∫⁻ w in Ioo 0 v, μ (B w : Set E)).toReal) a b := by
  let F := fun w => μ (B w : Set E)
  let I := fun v => ∫⁻ w in Ioo 0 v, F w
  have hf := (B b).isCompact.measure_lt_top (μ := μ)
  have hfin (v : ℝ) (hv : v ≤ b) : I v ≠ ∞ := by
    have h : I v ≤ ∫⁻ _w in Ioo 0 v, F b := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      exact measure_mono (hm hw.1 (ha.trans_le hab) (hw.2.le.trans hv))
    rw [setLIntegral_const,Real.volume_Ioo] at h
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hf.ne ENNReal.ofReal_ne_top) h
  refine ac_of_ordered_bound hab (C := (F b).toReal) ENNReal.toReal_nonneg ?_
  intro s hs t ht hst
  refine ⟨ENNReal.toReal_mono (hfin t ht.2) (lintegral_mono_set (Ioo_subset_Ioo le_rfl hst)),?_⟩
  have hsub : Ioo 0 t ⊆ Ioo 0 s ∪ Ico s t := by
    intro x hx
    rcases lt_or_ge x s with h|h
    · exact Or.inl ⟨hx.1,h⟩
    exact Or.inr ⟨h,hx.2⟩
  have hh : (∫⁻ w in Ico s t, F w) ≤ ∫⁻ _w in Ico s t, F b := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ico] with w hw
    exact measure_mono (hm ((ha.trans_le hs.1).trans_le hw.1) (ha.trans_le hab) (hw.2.le.trans ht.2))
  rw [setLIntegral_const,Real.volume_Ico] at hh
  have hu : I t ≤ I s + F b * ENNReal.ofReal (t-s) :=
    (lintegral_mono_set hsub).trans ((lintegral_union_le F _ _).trans (add_le_add le_rfl hh))
  have hne : F b * ENNReal.ofReal (t-s) ≠ ∞ := ENNReal.mul_ne_top hf.ne ENNReal.ofReal_ne_top
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin s hs.2,hne⟩) hu
  rw [ENNReal.toReal_add (hfin s hs.2) hne,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hst)] at h
  exact h

end P21481
