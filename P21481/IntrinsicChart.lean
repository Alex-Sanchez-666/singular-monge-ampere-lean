import P21481.IntrinsicRadialMap
import P21481.SelfadjointProjectionFactor
import P21481.AxisStretch
import P21481.ScaleMeasure
open MeasureTheory Measure Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem intrinsic_chart (μ : Measure E) [μ.IsAddHaarMeasure]
    (Q : E →L[ℝ] E) (hk : 2 ≤ Module.finrank ℝ (LinearMap.range Q.toLinearMap))
    (ν : Measure (LinearMap.range Q.toLinearMap)) [ν.IsAddHaarMeasure] :
    let W := LinearMap.range Q.toLinearMap
    ∃ (T : W ≃ₗ[ℝ] W) (c : ℝ≥0∞), 0 < c ∧ c ≠ ∞ ∧
      (LinearMap.adjoint Q.toLinearMap = Q.toLinearMap → ∀ w : W, (T w : E) = Q w) ∧
      (singularRadialMeasure μ).map Q =
        c • (singularRadialMeasure ν).map (fun w : W => (T w : E)) := by
  let W := LinearMap.range Q.toLinearMap
  by_cases hs : LinearMap.adjoint Q.toLinearMap = Q.toLinearMap
  · obtain ⟨hf,hi⟩ := selfadjoint_projection_factor Q hs
    obtain ⟨c,hc,ht,he⟩ := radial_map_factor μ Q W ν hk hf
    let L := Q.toLinearMap.rangeRestrict.comp W.subtype
    have hin : Function.Injective L := fun _ _ h => hi (congrArg Subtype.val h)
    exact ⟨L.linearEquivOfInjective hin rfl,c,hc,ht,fun _ _ => rfl,he⟩
  obtain ⟨U,c,hc,ht,hi,he⟩ := intrinsic_radial_map μ Q hk ν
  let L := Q.toLinearMap.rangeRestrict.comp
    (((LinearMap.ker Q.toLinearMap)ᗮ).subtype.comp U.toLinearEquiv.toLinearMap)
  have hin : Function.Injective L := fun _ _ h => hi (congrArg Subtype.val h)
  exact ⟨L.linearEquivOfInjective hin rfl,c,hc,ht,fun h => (hs h).elim,he⟩
end P21481
