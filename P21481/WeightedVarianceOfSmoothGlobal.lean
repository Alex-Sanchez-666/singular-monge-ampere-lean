import P21481.DistancePenaltyLimit
import P21481.GlobalEnergyMeasurable
import P21481.GlobalEnergyFinite
import P21481.LocalizeVariance
import P21481.SmoothGlobalVariance
import P21481.WeightedVarianceOfSmoothCompact
open Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

theorem smooth_compact_of_global (h : SmoothGlobalVariance μ) : SmoothCompactVariance μ := by
  intro A U V Z δ hd ha hc hn hu hv su sv lu lv lz
  obtain ⟨x,hx⟩ := hn
  have hA : A.Nonempty := ⟨x,interior_subset hx⟩
  obtain ⟨R,hR⟩ := ha.exists_bound_of_continuousOn lz.choose_spec.continuous.continuousOn
  have hr := (norm_nonneg _).trans (hR x (interior_subset hx))
  let q := fun n x => ENNReal.ofReal (Real.exp (-distancePenalty μ A n x))
  have hs : ContDiff ℝ 2 V := sv.of_le (by simp)
  have hi := global_energy_finite μ lu.choose_spec lv.choose_spec lz.choose_spec hv hs hd
  refine localize_variance μ ha.measurableSet hr hR (W := compactWeight U V δ)
    ?_ (global_energy_measurable Z su.continuous hv hs hd) hi (q := q) ?_ ?_ ?_ ?_
  · intro a
    have hU := su.continuous
    have hV := sv.continuous
    have hZ := lz.choose_spec.continuous
    unfold compactWeight
    fun_prop
  · intro n
    have hp := (distancePenalty_smooth μ A n).continuous
    unfold q
    fun_prop
  · intro n y
    exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (distancePenalty_nonneg μ A n y)))
  · intro y
    have he := ENNReal.tendsto_ofReal (distancePenalty_factor μ ha.isClosed hA y)
    by_cases hy : y ∈ A <;> simpa [hy,q] using he
  · intro n
    obtain ⟨K,hK⟩ := distancePenalty_lipschitz μ A n
    obtain ⟨a,he⟩ := h (U + distancePenalty μ A n) V Z δ hd
      (hu.add (distancePenalty_convex μ ha hc hA n)) hv
      (su.add (distancePenalty_smooth μ A n)) sv ⟨_,lu.choose_spec.add hK⟩ lv lz
    refine ⟨a,?_⟩
    simp only [jacobianEnergy,compactWeight_add_penalty] at he
    exact he

theorem weighted_variance_of_smooth_global (h : SmoothGlobalVariance μ) :
    WeightedVarianceBound μ :=
  weighted_variance_of_smooth_compact μ (smooth_compact_of_global μ h)

end P21481
