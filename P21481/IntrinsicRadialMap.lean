import P21481.RadialMapFactor
import P21481.RadialMapIsometry
import P21481.AxisStretch
import P21481.ScaleMeasure
open MeasureTheory Measure Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem intrinsic_radial_map (μ : Measure E) [μ.IsAddHaarMeasure]
    (Q : E →L[ℝ] E) (hk : 2 ≤ Module.finrank ℝ (LinearMap.range Q.toLinearMap))
    (ν : Measure (LinearMap.range Q.toLinearMap)) [ν.IsAddHaarMeasure] :
    let V := (LinearMap.ker Q.toLinearMap)ᗮ
    let W := LinearMap.range Q.toLinearMap
    ∃ (U : W ≃ₗᵢ[ℝ] V) (c : ℝ≥0∞), 0 < c ∧ c ≠ ∞ ∧
      Function.Injective (fun w : W => Q (U w)) ∧
      (singularRadialMeasure μ).map Q =
        c • (singularRadialMeasure ν).map (fun w : W => Q (U w)) := by
  let V := (LinearMap.ker Q.toLinearMap)ᗮ
  let W := LinearMap.range Q.toLinearMap
  obtain ⟨hf,hd,hi⟩ := kernel_projection_factor Q
  let U : W ≃ₗᵢ[ℝ] V := (stdOrthonormalBasis ℝ W).equiv (stdOrthonormalBasis ℝ V)
    (finCongr hd.symm)
  have : IsAddHaarMeasure (ν.map U) :=
    U.toLinearEquiv.toContinuousLinearEquiv.isAddHaarMeasure_map ν
  obtain ⟨c,hc,ht,he⟩ := radial_map_factor μ Q V (ν.map U) (hk.trans_eq hd.symm) hf
  refine ⟨U,c,hc,ht,hi.comp U.injective,?_⟩
  have hm : Measurable (fun v : V => Q v) := Q.continuous.measurable.comp measurable_subtype_coe
  rw [he,← radial_map_isometry ν U,Measure.map_map hm U.continuous.measurable]
  rfl
end P21481
