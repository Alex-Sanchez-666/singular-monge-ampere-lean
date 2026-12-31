import P21481.ProjectionRigidityOfMoment
import P21481.RayCutMoment
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem volume_primitive_increment (μ : Measure E) [μ.IsAddHaarMeasure]
    {B : ℝ → NonemptyCompacts E} (hm : MonotoneOn (fun v => (B v : Set E)) (Ioi 0))
    {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    (t-s) * μ.real (B s : Set E) ≤ volumePrimitive μ B t - volumePrimitive μ B s := by
  let F := fun w => μ (B w : Set E)
  let I := fun v => ∫⁻ w in Ioo 0 v, F w
  have hf (v : ℝ) (hv : 0 < v) : I v ≠ ∞ := by
    have h : I v ≤ ∫⁻ _w in Ioo 0 v, F v := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      exact measure_mono (hm hw.1 hv hw.2.le)
    rw [setLIntegral_const,Real.volume_Ioo] at h
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (B v).isCompact.measure_lt_top.ne
      ENNReal.ofReal_ne_top) h
  have hu : I s + ENNReal.ofReal (t-s) * F s ≤ I t := by
    rw [mul_comm,← Real.volume_Ico,← setLIntegral_const]
    have hd : Disjoint (Ioo 0 s) (Ico s t) := disjoint_left.mpr fun _ h k => h.2.not_ge k.1
    have hsub : Ioo 0 s ∪ Ico s t ⊆ Ioo 0 t :=
      fun _ hx => hx.elim (fun h => ⟨h.1,h.2.trans hst⟩) (fun h => ⟨hs.trans_le h.1,h.2⟩)
    have h := lintegral_mono_set (μ := volume) (f := F) hsub
    rw [lintegral_union measurableSet_Ico hd] at h
    refine le_trans (add_le_add le_rfl (lintegral_mono_ae ?_)) h
    filter_upwards [ae_restrict_mem measurableSet_Ico] with w hw
    exact measure_mono (hm hs (hs.trans_le hw.1) hw.1)
  have h := ENNReal.toReal_mono (hf t (hs.trans hst)) hu
  rw [ENNReal.toReal_add (hf s hs) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (B s).isCompact.measure_lt_top.ne),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hst.le)] at h
  exact le_sub_iff_add_le'.mpr h

end P21481
