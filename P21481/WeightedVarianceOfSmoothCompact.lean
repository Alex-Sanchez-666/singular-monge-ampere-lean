import P21481.CompactWeightBounds
import P21481.RegularizedFlatWeight
import P21481.SmoothCompactVariance
import P21481.VariancePotentialLimit
import P21481.WeightedVarianceOfRegularized
import P21481.MollifiedPotential
import P21481.MeasurableShiftedEnergy
import P21481.BoundedVarianceLimit
import P21481.SmoothAverage
import P21481.UnitMollifier
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import P21481.HessianKernelLimit
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

open scoped ENNReal

theorem regularized_of_smooth_compact (h : SmoothCompactVariance μ) :
    RegularizedVarianceBound μ := by
  apply regularized_of_flat_weight μ
  intro A U V Z B δ hd ha hc hn hu hv lu lv lz he
  obtain ⟨K,hK⟩ := lu
  obtain ⟨L,hL⟩ := lv
  obtain ⟨P,hP⟩ := lz
  let t := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hp (n : ℕ) : 0 < t n := by unfold t; positivity
  have ht : Tendsto t atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall hp⟩
  let W := fun n => compactWeight (smoothAverage μ (unitMollifier μ) U (t n))
    (smoothAverage μ (unitMollifier μ) V (t n)) δ
  obtain ⟨M,hM⟩ := compactWeight_bound μ hK hL hd ha
  obtain ⟨R,hR⟩ := ha.exists_bound_of_continuousOn hP.continuous.continuousOn
  obtain ⟨x,hx⟩ := hn
  have hr := (norm_nonneg _).trans (hR x (interior_subset hx))
  have : IsFiniteMeasure (μ.restrict A) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact ha.measure_lt_top⟩
  have hs := ae_restrict_mem (μ := μ) ha.measurableSet
  refine variance_potential_limit μ (μ.restrict A) hP hr (hs.mono hR) hv hd ht hp
    (W := W) (M := M) ?_ ?_ ?_ he ?_
  · intro n
    have hu' := (mollified_lipschitz μ hK (t n)).continuous
    have hv' := (mollified_lipschitz μ hL (t n)).continuous
    unfold W compactWeight
    fun_prop
  · filter_upwards [hs] with y hy
    intro n
    apply hM y hy
    rw [abs_of_pos (hp n)]
    unfold t
    exact div_le_one_of_le₀ (by simp) (by positivity)
  · intro y
    exact (compactWeight_limit μ hK hL δ y).comp tendsto_one_div_add_atTop_nhds_zero_nat
  · intro n
    exact h A _ _ Z δ hd ha hc ⟨x,hx⟩ (smoothAverage_convex μ hu (t n))
      (smoothAverage_convex μ hv (t n)) (smoothAverage_infty μ hK.continuous (hp n).ne')
      (smoothAverage_infty μ hL.continuous (hp n).ne') ⟨K,mollified_lipschitz μ hK _⟩
      ⟨L,mollified_lipschitz μ hL _⟩ ⟨P,hP⟩

theorem weighted_variance_of_smooth_compact (h : SmoothCompactVariance μ) :
    WeightedVarianceBound μ :=
  weighted_variance_of_regularized μ (regularized_of_smooth_compact μ h)

end P21481
