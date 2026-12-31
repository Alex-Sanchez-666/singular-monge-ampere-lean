import P21481.RadialIntegral
import P21481.DepthVolumeLe
import P21481.DepthContract
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def radialMass (μ : Measure E) (B : ℝ → NonemptyCompacts E) (v : ℝ) :=
  ∫⁻ x in (B v : Set E), ENNReal.ofReal ⟪x,gradient (limitHeight B) x⟫ ∂μ

theorem radial_mass_bound (μ : Measure E) [μ.IsAddHaarMeasure] {B : ℝ → NonemptyCompacts E}
    (hm : MonotoneOn (fun v => (B v : Set E)) (Ioi 0))
    (hc : ConvexOn ℝ (heightDomain B) (limitHeight B))
    (hB : ∀ w > 0, Convex ℝ (B w : Set E)) (hz : ∀ w > 0, (0:E) ∈ (B w : Set E))
    {v : ℝ} (hv : 0 < v) :
    radialMass μ B v ≠ ∞ ∧ (radialMass μ B v).toReal ≤
      (Module.finrank ℝ E : ℝ) * volumePrimitive μ B v := by
  let D := interior (B v : Set E)
  have hd := hc.subset (show D ⊆ heightDomain B from fun _ hx => ⟨v,hv,hx⟩) (hB v hv).interior
  have hb (x : E) (hx : x ∈ D) : 0 ≤ limitHeight B x ∧ limitHeight B x ≤ v :=
    ⟨height_layer_floor B hm hv (interior_subset hx) (Or.inl rfl),
      csInf_le (show BddBelow {t : ℝ | 0 < t ∧ x ∈ (B t : Set E)} from
        ⟨0,fun _ ht => ht.1.le⟩) (show v ∈ {t : ℝ | 0 < t ∧ x ∈ (B t : Set E)} from
        ⟨hv,interior_subset hx⟩)⟩
  have hi := depth_volume_le μ hm hv (depth_measurable isOpen_interior hd v)
    (fun x => (depth_bounds hv.le hb x).2)
  have hf : (∫⁻ w in Ioo 0 v, μ (B w : Set E)) ≠ ∞ := by
    have hl : (∫⁻ w in Ioo 0 v, μ (B w : Set E)) ≤ ∫⁻ _ in Ioo 0 v, μ (B v : Set E) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      exact measure_mono (hm hw.1 hv hw.2.le)
    rw [setLIntegral_const,Real.volume_Ioo] at hl
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (B v).isCompact.measure_lt_top.ne
      ENNReal.ofReal_ne_top) hl
  have hr := (radial_integral_le μ hv.le isOpen_interior hd hb
    (fun _ h => depth_contract hB hz hv h) (ne_top_of_le_ne_top hf hi)).trans
      (mul_le_mul_of_nonneg_left hi zero_le)
  have ha : ∀ᵐ y ∂μ, y ∉ frontier (B v : Set E) := by
    rw [ae_iff]
    simpa using (hB v hv).addHaar_frontier μ
  have he : (B v : Set E) =ᵐ[μ] D := by
    filter_upwards [ha] with x hx
    apply propext
    exact ⟨fun h => Classical.byContradiction fun hn => hx ⟨subset_closure h,hn⟩,fun h => interior_subset h⟩
  rw [radialMass,Measure.restrict_congr_set he]
  have hfin := ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Module.finrank ℝ E)) hf
  refine ⟨ne_top_of_le_ne_top hfin hr,?_⟩
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_natCast,volumePrimitive] using ENNReal.toReal_mono hfin hr

end P21481
