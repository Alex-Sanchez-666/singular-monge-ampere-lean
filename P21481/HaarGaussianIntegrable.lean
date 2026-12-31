import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import P21481.WeightedVarianceOfSmoothCompact
open Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

theorem haar_gaussian_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : E => Real.exp (-b * ‖x‖^2)) μ := by
  cases subsingleton_or_nontrivial E with
  | inl h =>
    have hc : Continuous (fun x : E => Real.exp (-b * ‖x‖^2)) := by fun_prop
    exact hc.integrable_of_hasCompactSupport (Set.finite_univ.isCompact.of_isClosed_subset
      (isClosed_tsupport _) (subset_univ _))
  | inr h =>
    apply (integrable_fun_norm_addHaar μ (f := fun r => Real.exp (-b * r^2))).mpr
    simpa only [Real.rpow_natCast,smul_eq_mul] using
      integrableOn_rpow_mul_exp_neg_mul_sq hb
        (s := ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) (by exact lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (Nat.cast_nonneg _))

end P21481
