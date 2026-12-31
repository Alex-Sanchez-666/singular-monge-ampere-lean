import P21481.WeightedVarianceOfSmoothGlobal
import P21481.GradientHessian
open Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

theorem compactWeight_square {U V g : E → ℝ} {K L P : NNReal} (hu : LipschitzWith K U)
    (hv : LipschitzWith L V) (hg : LipschitzWith P g) {δ : ℝ} (hd : 0 < δ) :
    Integrable (fun x => compactWeight U V δ x * g x ^ 2) μ := by
  have hc := hu.continuous
  have hc' := hv.continuous
  have hc'' := hg.continuous
  let M := 2 * (g 0)^2 + 8 * (P:ℝ)^2 / δ
  have hi := (compactWeight_integrable μ hu hv (half_pos hd)).mul_const M
  refine hi.mono' (by unfold compactWeight; fun_prop) (Eventually.of_forall fun x => ?_)
  have hl := hg.dist_le_mul x 0
  rw [Real.dist_eq,dist_zero_right] at hl
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs] at h1
  have h2 : g x ^ 2 ≤ 2 * g 0 ^ 2 + 2 * (P:ℝ)^2 * ‖x‖^2 := by
    nlinarith only [h1,sq_nonneg (g x - 2 * g 0)]
  let r := δ * ‖x‖^2 / 4
  have h3 : g x ^ 2 ≤ Real.exp r * M := by
    refine h2.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp r)
      (by unfold M; positivity)))
    unfold M r
    field_simp
    nlinarith only [sq_nonneg (P:ℝ),sq_nonneg (δ * ‖x‖ * g 0)]
  have he : compactWeight U V (δ/2) x = compactWeight U V δ x * Real.exp r := by
    unfold compactWeight r
    rw [← Real.exp_add]
    congr 1
    ring
  have hp : 0 ≤ compactWeight U V δ x := (Real.exp_pos _).le
  rw [Real.norm_of_nonneg (mul_nonneg hp (sq_nonneg _)),he,mul_assoc]
  exact mul_le_mul_of_nonneg_left h3 hp

end P21481
