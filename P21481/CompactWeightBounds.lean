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

theorem compactWeight_limit {U V : E → ℝ} {K L : NNReal}
    (hu : LipschitzWith K U) (hv : LipschitzWith L V) (δ : ℝ) (x : E) :
    Tendsto (fun t => compactWeight (smoothAverage μ (unitMollifier μ) U t)
      (smoothAverage μ (unitMollifier μ) V t) δ x) (𝓝 0) (𝓝 (compactWeight U V δ x)) :=
  (Real.continuous_exp.tendsto _).comp ((mollified_value_limit μ hu x).neg.sub
    ((mollified_value_limit μ hv x).add (tendsto_const_nhds (x := δ * ‖x‖^2 / 2))))

theorem compactWeight_bound {U V : E → ℝ} {K L : NNReal}
    (hu : LipschitzWith K U) (hv : LipschitzWith L V) {δ : ℝ} (hd : 0 < δ)
    {A : Set E} (ha : IsCompact A) :
    ∃ M : ℝ, ∀ x ∈ A, ∀ t : ℝ, |t| ≤ 1 →
      compactWeight (smoothAverage μ (unitMollifier μ) U t)
        (smoothAverage μ (unitMollifier μ) V t) δ x ≤ M := by
  obtain ⟨r,hr⟩ := ha.exists_bound_of_continuousOn hu.continuous.continuousOn
  obtain ⟨s,hs⟩ := ha.exists_bound_of_continuousOn hv.continuous.continuousOn
  refine ⟨Real.exp (r+s+K+L),?_⟩
  intro x hx t ht
  have h1 := (mollified_error μ hu t x).trans (mul_le_of_le_one_right K.coe_nonneg ht)
  have h2 := (mollified_error μ hv t x).trans (mul_le_of_le_one_right L.coe_nonneg ht)
  rw [Real.dist_eq] at h1 h2
  have h3 := hr x hx
  have h4 := hs x hx
  rw [Real.norm_eq_abs] at h3 h4
  apply Real.exp_le_exp.mpr
  linarith only [(abs_le.mp h1).1,(abs_le.mp h2).1,(abs_le.mp h3).1,(abs_le.mp h4).1,
    show 0 ≤ δ * ‖x‖^2 / 2 by positivity]

theorem smoothAverage_infty {V : E → ℝ} (hv : Continuous V) {t : ℝ} (ht : t ≠ 0) :
    ContDiff ℝ (⊤ : ENat) (smoothAverage μ (unitMollifier μ) V t) := by
  have hf : ContDiff ℝ (⊤ : ENat) (unitMollifier μ) :=
    (⟨1/2,1,by norm_num,by norm_num⟩ : ContDiffBump (0:E)).contDiff_normed
  exact smoothAverage_smooth μ (unitMollifier_compact μ) hf hv ht

end P21481
