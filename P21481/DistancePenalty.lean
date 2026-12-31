import P21481.WeightedVarianceOfSmoothCompact
open Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

noncomputable def barrierScale (n : ℕ) : ℝ := (1 / ((n:ℝ) + 1))^2

theorem barrierScale_pos (n : ℕ) : 0 < barrierScale n := by
  unfold barrierScale
  positivity

noncomputable def distancePenalty (A : Set E) (n : ℕ) (x : E) : ℝ :=
  ((n:ℝ) + 1) * smoothAverage μ (unitMollifier μ) (infDist · A) (barrierScale n) x

theorem distancePenalty_nonneg (A : Set E) (n : ℕ) (x : E) :
    0 ≤ distancePenalty μ A n x := by
  unfold distancePenalty smoothAverage
  exact mul_nonneg (by positivity) (integral_nonneg fun u =>
    mul_nonneg ((unitMollifier_spec μ).2.2.1 u) infDist_nonneg)

theorem distancePenalty_error (A : Set E) (n : ℕ) (x : E) :
    |distancePenalty μ A n x - ((n:ℝ)+1) * infDist x A| ≤ 1 / ((n:ℝ)+1) := by
  have he := mollified_error μ (lipschitz_infDist_pt A) (barrierScale n) x
  rw [Real.dist_eq,abs_of_pos (barrierScale_pos n),NNReal.coe_one,one_mul] at he
  unfold distancePenalty
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n:ℝ)+1)).trans_eq ?_
  unfold barrierScale
  field_simp

end P21481
