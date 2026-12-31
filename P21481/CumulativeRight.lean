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

theorem cumulative_right {F : ℝ → ℝ≥0∞} (hm : MonotoneOn F (Ioi 0))
    (hf : ∀ w > 0, F w ≠ ∞) {v : ℝ} (hv : 0 < v)
    (ht : Tendsto (fun t => (F t).toReal) (𝓝[>] v) (𝓝 (F v).toReal)) :
    HasDerivWithinAt (fun t => (∫⁻ w in Ioo 0 t, F w).toReal) (F v).toReal (Ioi v) v := by
  let I := fun t => ∫⁻ w in Ioo 0 t, F w
  have hi : I v ≠ ∞ := by
    have h : I v ≤ ∫⁻ _w in Ioo 0 v, F v := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      exact hm hw.1 hv hw.2.le
    rw [setLIntegral_const,Real.volume_Ioo] at h
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (hf v hv) ENNReal.ofReal_ne_top) h
  have he : ∀ᶠ t in 𝓝[>] v,
      (F v).toReal ≤ slope (fun s => (I s).toReal) v t ∧
      slope (fun s => (I s).toReal) v t ≤ (F t).toReal := by
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have hvt : v < t := ht'
    have hp := hv.trans hvt
    have hl : (∫⁻ _w in Ico v t, F v) ≤ ∫⁻ w in Ico v t, F w := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ico] with w hw
      exact hm hv (hv.trans_le hw.1) hw.1
    have hu : (∫⁻ w in Ico v t, F w) ≤ ∫⁻ _w in Ico v t, F t := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ico] with w hw
      exact hm (hv.trans_le hw.1) hp hw.2.le
    rw [setLIntegral_const,Real.volume_Ico] at hl hu
    have hne := ENNReal.mul_ne_top (hf t hp) (show ENNReal.ofReal (t-v) ≠ ∞ from ENNReal.ofReal_ne_top)
    have hJ := ne_top_of_le_ne_top hne hu
    have hlo := ENNReal.toReal_mono hJ hl
    have hhi := ENNReal.toReal_mono hne hu
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr hvt.le)] at hlo hhi
    have hset : Ioo 0 t = Ioo 0 v ∪ Ico v t := by
      ext x
      simp only [mem_Ioo,mem_union,mem_Ico]
      constructor
      · intro hx
        exact (lt_or_ge x v).imp (fun h => ⟨hx.1,h⟩) (fun h => ⟨h,hx.2⟩)
      exact fun hx => hx.elim (fun h => ⟨h.1,h.2.trans hvt⟩) (fun h => ⟨hv.trans_le h.1,h.2⟩)
    have hdis : Disjoint (Ioo 0 v) (Ico v t) :=
      disjoint_left.mpr fun _ h k => h.2.not_ge k.1
    simp only [slope_def_field,I,hset,lintegral_union measurableSet_Ico hdis]
    rw [ENNReal.toReal_add hi hJ,add_sub_cancel_left,le_div_iff₀ (sub_pos.mpr hvt),
      div_le_iff₀ (sub_pos.mpr hvt)]
    exact ⟨hlo,hhi⟩
  rw [hasDerivWithinAt_iff_tendsto_slope' (show v ∉ Ioi v by simp)]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)

end P21481
