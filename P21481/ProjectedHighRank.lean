import P21481.AdjointScaledRestriction
import P21481.CancelChart
import P21481.RadialChartScale
import P21481.WeightedGradientMap
import P21481.LimitGradientLaw
import P21481.ProjectedWeightShape
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open scoped InnerProductSpace

theorem projected_high_rank [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Q : E →L[ℝ] E} {m : ℝ} {ρ : Measure E} (h : ProjectedViewLaw μ Q m ρ)
    (hQ : LinearMap.adjoint Q.toLinearMap = Q.toLinearMap)
    (hk : 2 ≤ Module.finrank ℝ (LinearMap.range Q.toLinearMap))
    (ν : Measure (LinearMap.range Q.toLinearMap)) [ν.IsAddHaarMeasure]
    (T : LinearMap.range Q.toLinearMap ≃ₗ[ℝ] LinearMap.range Q.toLinearMap)
    {a : ℝ} (ha : 0 < a) (ht : ∀ z : LinearMap.range Q.toLinearMap, (T z:E) = a • Q z)
    (ξ : Measure (LinearMap.range Q.toLinearMap))
    (he : ξ.map (fun z => (LinearMap.adjoint T.toLinearMap z : E)) = ρ) :
    ∃ d : ℝ≥0∞, 0 < d ∧ d ≠ ∞ ∧ ξ = d • singularRadialMeasure ν := by
  let W := LinearMap.range Q.toLinearMap
  have : Nontrivial W := Module.finrank_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 2) hk)
  obtain ⟨U,c,hc,hf,hu,hr⟩ := h.intrinsic hk ν
  have hs := adjoint_scaled_restriction Q hQ W T a ht
  have hs' := radial_chart_scale W ν T U ha (fun z => by rw [ht,hu hQ])
  let d := c * ENNReal.ofReal a
  have hd := ENNReal.mul_pos hc.ne' (ENNReal.ofReal_pos.mpr ha).ne'
  refine ⟨d,hd,ENNReal.mul_ne_top hf ENNReal.ofReal_ne_top,cancel_chart W T ?_⟩
  have hm : Measurable (fun z : W => (T z:E)) :=
    (continuous_subtype_val.comp T.toLinearMap.continuous_of_finiteDimensional).measurable
  rw [hs,hr,hs',smul_smul] at he
  rw [Measure.map_smul d hm.aemeasurable]
  exact he

end P21481
