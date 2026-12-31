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

theorem variance_potential_limit (ν : Measure E) [IsFiniteMeasure ν]
    {Z : E → E} {K : NNReal} (hz : LipschitzWith K Z)
    {R : ℝ} (hr : 0 ≤ R) (hb : ∀ᵐ x ∂ν, ‖Z x‖ ≤ R)
    {V : E → ℝ} (hv : ConvexOn ℝ univ V) {δ : ℝ} (hd : 0 < δ)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[>] 0)) (hp : ∀ n, 0 < t n)
    {W : ℕ → E → ℝ} {w : E → ℝ} {M : ℝ} {B : E → ℝ≥0∞}
    (hw : ∀ n, Continuous (W n)) (hm : ∀ᵐ x ∂ν, ∀ n, W n x ≤ M)
    (hl : ∀ x, Tendsto (fun n => W n x) atTop (𝓝 (w x)))
    (he : ∀ᵐ x ∂ν, ∃ (C : E →L[ℝ] E) (L : E →ₗ[ℝ] E),
      SecondExpansion V x (gradient V x) C ∧ (∀ v, L (C v + δ • v) = v) ∧
      jacobianEnergy (w x) (fderiv ℝ Z x).toLinearMap L ≤ B x)
    (ha : ∀ n, ∃ a : E, (∫⁻ x, ENNReal.ofReal (W n x) * ENNReal.ofReal (‖Z x - a‖^2) ∂ν) ≤
      ∫⁻ x, jacobianEnergy (W n x) (fderiv ℝ Z x).toLinearMap
        (shiftedInverse (fderiv ℝ (gradient (smoothAverage μ (unitMollifier μ) V (t n))) x).toLinearMap δ) ∂ν) :
    ∃ a : E, (∫⁻ x, ENNReal.ofReal (w x) * ENNReal.ofReal (‖Z x - a‖^2) ∂ν) ≤ ∫⁻ x, B x ∂ν := by
  let D := fun n x => (fderiv ℝ (gradient (smoothAverage μ (unitMollifier μ) V (t n))) x).toLinearMap
  let J := fun x => (fderiv ℝ Z x).toLinearMap
  let H := ENNReal.ofReal M * ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * ((K:ℝ)^2 / δ))
  have hc := continuousOn_univ.mp (hv.continuousOn isOpen_univ)
  have hn (n : ℕ) (x v : E) : 0 ≤ ⟪D n x v,v⟫ := mollified_hessian_nonneg μ hv (hp n).ne' x v
  refine bounded_variance_limit ν (Z := fun _ => Z) (z := Z)
    hr (fun _ => hb) (Eventually.of_forall fun _ => tendsto_const_nhds)
    (W := W) (w := w) (H := fun _ => H) (K := K) (D := D)
    (T := fun n x => shiftedInverse (D n x) δ) (A := fun _ => J) (J := J)
    hd ?_ ?_ ?_ ?_ ?_ ha
  · intro n a
    have h1 := hw n
    have h2 := hz.continuous
    exact Measurable.aemeasurable (by fun_prop)
  · intro n
    refine measurable_shifted_energy hd (hn n) ?_ (measurable_fderiv ℝ Z) (hw n)
    intro v
    have hf := smoothAverage_smooth μ (n := 2) (unitMollifier_compact μ)
      (unitMollifier_spec μ).1 hc (hp n).ne'
    have hg : ContDiff ℝ 1 (gradient (smoothAverage μ (unitMollifier μ) V (t n))) :=
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
        (hf.fderiv_right (by norm_num))
    exact (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (measure_ne_top _ _)
  · filter_upwards [hm] with x hx
    intro n
    refine ⟨hn n x,shiftedInverse_apply hd (hn n x),?_,?_⟩
    · intro v
      exact ((fderiv ℝ Z x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hz) (norm_nonneg v))
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hx n)) bot_le
  · filter_upwards [he] with x hx
    obtain ⟨C,L,hs,hi,he'⟩ := hx
    exact ⟨hl x,fun _ => tendsto_const_nhds,C.toLinearMap,L,hi,
      fun v => (hs.mollified_hessian hc μ v).comp ht,he'⟩

end P21481
