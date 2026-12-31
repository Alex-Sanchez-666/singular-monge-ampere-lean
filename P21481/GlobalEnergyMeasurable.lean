import P21481.WeightedVarianceOfSmoothCompact
open Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


theorem global_energy_measurable {U V : E → ℝ} (Z : E → E) (hu : Continuous U)
    (hc : ConvexOn ℝ univ V) (hs : ContDiff ℝ 2 V) {δ : ℝ} (hd : 0 < δ) :
    Measurable fun x => jacobianEnergy (compactWeight U V δ x) (fderiv ℝ Z x).toLinearMap
      (shiftedInverse (fderiv ℝ (gradient V) x).toLinearMap δ) := by
  have hg : ContDiff ℝ 1 (gradient V) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      (hs.fderiv_right (by norm_num))
  have hv := hs.continuous
  exact measurable_shifted_energy (C := fun x => (fderiv ℝ (gradient V) x).toLinearMap)
    hd (convex_hessian_nonneg hc hs)
    (fun v => (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    (measurable_fderiv ℝ Z) (by unfold compactWeight; fun_prop)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem compactWeight_add_penalty (U V P : E → ℝ) (δ : ℝ) (x : E) (b : ℝ≥0∞) :
    ENNReal.ofReal (compactWeight (U + P) V δ x) * b =
      ENNReal.ofReal (Real.exp (-P x)) * (ENNReal.ofReal (compactWeight U V δ x) * b) := by
  unfold compactWeight
  rw [Pi.add_apply,show -(U x + P x) - (V x + δ * ‖x‖^2 / 2) =
    -P x + (-U x - (V x + δ * ‖x‖^2 / 2)) by ring,Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le,mul_assoc]

end P21481
