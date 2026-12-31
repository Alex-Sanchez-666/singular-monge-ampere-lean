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

omit [μ.IsAddHaarMeasure] in
theorem regularized_of_flat_weight
    (h : ∀ (A : Set E) (U V : E → ℝ) (Z : E → E) (B : E → ℝ≥0∞) (δ : ℝ), 0 < δ →
      IsCompact A → Convex ℝ A → (interior A).Nonempty →
      ConvexOn ℝ univ U → ConvexOn ℝ univ V →
      (∃ K, LipschitzWith K U) → (∃ K, LipschitzWith K V) → (∃ K, LipschitzWith K Z) →
      (∀ᵐ x ∂μ.restrict A, ∃ (C : E →L[ℝ] E) (L : E →ₗ[ℝ] E),
        SecondExpansion V x (gradient V x) C ∧ (∀ v, L (C v + δ • v) = v) ∧
        jacobianEnergy (compactWeight U V δ x) (fderiv ℝ Z x).toLinearMap L ≤ B x) →
      ∃ a : E, (∫⁻ x in A, ENNReal.ofReal (compactWeight U V δ x) *
        ENNReal.ofReal (‖Z x - a‖^2) ∂μ) ≤ ∫⁻ x in A, B x ∂μ) :
    RegularizedVarianceBound μ := by
  intro A U V Z B δ hd ha hc hn hu hv lu lv lz he
  let d := fun x => ENNReal.ofReal (Real.exp (-U x))
  have hU := lu.choose_spec.continuous
  have hm : Measurable d := by unfold d; fun_prop
  rw [restrict_withDensity ha.measurableSet,ae_withDensity_iff hm] at he
  have hi := lintegral_withDensity_eq_lintegral_mul_non_measurable (μ.restrict A)
    hm (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))
  have hh := h A U V Z (fun x => d x * B x) δ hd ha hc hn hu hv lu lv lz
  refine Exists.elim (hh ?_) ?_
  · filter_upwards [he] with x hx
    obtain ⟨C,L,hs,_,ht,hb⟩ := hx (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    refine ⟨C,L,hs,ht,?_⟩
    rw [jacobianEnergy,compactWeight_mul]
    exact mul_le_mul_of_nonneg_left hb bot_le
  · intro a hh'
    refine ⟨a,?_⟩
    rw [restrict_withDensity ha.measurableSet,hi,hi]
    simp only [compactWeight_mul] at hh'
    exact hh'

end P21481
