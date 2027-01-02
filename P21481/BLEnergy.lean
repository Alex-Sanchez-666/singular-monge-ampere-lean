import P21481.BLVarianceGap
import P21481.BLCompleteSquare
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open scoped NNReal
variable {F g : E → ℝ} {x : E} {R m : ℝ}
open scoped ENNReal
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem bl_of_real_estimate {A : E → ℝ} {c : ℝ} (hf : Continuous F) (hg : Continuous g)
    (ha : ∀ x, 0 ≤ A x)
    (h : (∫ x in ball (0:E) R, Real.exp (-F x) * (g x - c)^2 ∂μ) ≤
      ∫ x in ball (0:E) R, Real.exp (-F x) * A x ∂μ) :
    (∫⁻ x in ball (0:E) R, ENNReal.ofReal (Real.exp (-F x)) * ENNReal.ofReal ((g x-c)^2) ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (-F x)) * ENNReal.ofReal (A x) ∂μ := by
  have hi := bl_ball_integrable μ R (show Continuous (fun x => Real.exp (-F x) * (g x-c)^2) by fun_prop)
  simp_rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
  apply (ENNReal.ofReal_le_ofReal h).trans
  by_cases hj : IntegrableOn (fun x => Real.exp (-F x) * A x) (ball (0:E) R) μ
  · rw [ofReal_integral_eq_lintegral_ofReal hj
      (Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le (ha x))]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  rw [integral_undef hj,ENNReal.ofReal_zero]
  exact bot_le

omit [MeasurableSpace E] [BorelSpace E] in
theorem bl_energy_nonneg (hf : ContDiff ℝ 2 F)
    (hp : ∀ v, v ≠ 0 → 0 < ⟪fderiv ℝ (gradient F) x v,v⟫)
    (L : E →ₗ[ℝ] E) (hl : ∀ v, L (fderiv ℝ (gradient F) x v) = v)
    (w : E) : 0 ≤ ⟪w,L w⟫ := by
  have he := bl_complete_square hf L hl w 0 1
  have hh := bl_form_nonneg hf hp ((0:E) - (1:ℝ) • L w)
  rw [inner_zero_right,show lineSecond F x 0 = 0 by simp [lineSecond]] at he
  linarith
end P21481
