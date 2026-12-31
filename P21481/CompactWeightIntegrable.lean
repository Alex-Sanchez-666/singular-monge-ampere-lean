import P21481.HaarGaussianIntegrable
import P21481.WeightedVarianceOfSmoothCompact
open Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

theorem compactWeight_integrable {U V : E → ℝ} {K L : NNReal} (hu : LipschitzWith K U)
    (hv : LipschitzWith L V) {δ : ℝ} (hd : 0 < δ) : Integrable (compactWeight U V δ) μ := by
  let c := -U 0 - V 0 + ((K:ℝ)+L)^2 / δ
  have h := (haar_gaussian_integrable μ (by positivity : 0 < δ / 4)).const_mul (Real.exp c)
  have hU := hu.continuous
  have hV := hv.continuous
  refine h.mono' (by unfold compactWeight; fun_prop) (Eventually.of_forall fun x => ?_)
  change ‖compactWeight U V δ x‖ ≤ Real.exp c * Real.exp (-(δ / 4) * ‖x‖^2)
  rw [compactWeight,Real.norm_of_nonneg (Real.exp_pos _).le,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 := hu.dist_le_mul x 0
  have h2 := hv.dist_le_mul x 0
  rw [Real.dist_eq,dist_zero_right] at h1 h2
  have he : ((K:ℝ)+L) * ‖x‖ ≤ ((K:ℝ)+L)^2 / δ + δ / 4 * ‖x‖^2 := by
    field_simp
    nlinarith only [sq_nonneg ((K:ℝ)+L - δ / 2 * ‖x‖)]
  unfold c
  linarith only [(abs_le.mp h1).1,(abs_le.mp h2).1,he]

end P21481
