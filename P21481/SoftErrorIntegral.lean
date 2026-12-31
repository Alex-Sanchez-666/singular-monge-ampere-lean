import P21481.SoftRadialError
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
open Real Set MeasureTheory Filter
open scoped ENNReal
namespace P21481

open Topology

theorem soft_error_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {r : X → ℝ} (hr : Measurable r) (hp : ∀ᵐ x ∂μ, 0 < r x)
    {b : ℝ} (hb : 1 < b)
    (hf : (∫⁻ x, ENNReal.ofReal (exp (-(r x ^ b)) * (1 / (b * r x^b))) ∂μ) ≠ ∞)
    {η : ℕ → ℝ} (he : ∀ n, 0 < η n) (ht : Tendsto η atTop (𝓝[>] 0)) :
    Tendsto (fun n => ∫⁻ x,
      ENNReal.ofReal (exp (-(r x ^ b)) * softRadialError b (η n) (r x)) ∂μ)
        atTop (𝓝 0) := by
  let B := fun x => ENNReal.ofReal (exp (-(r x^b)) * (1 / (b*r x^b))) *
    ENNReal.ofReal (b-1)⁻¹
  rw [← lintegral_zero (μ := μ)]
  apply tendsto_lintegral_of_dominated_convergence B
  · intro n
    unfold softRadialError
    fun_prop
  · intro n
    filter_upwards [hp] with x hx
    unfold B
    have hb' : 0 < b := by linarith
    rw [← ENNReal.ofReal_mul (by positivity),mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (softRadialError_bound hb (he n).le hx).2 (exp_pos _).le)
  · unfold B
    rw [lintegral_mul_const _ (by fun_prop)]
    exact ENNReal.mul_ne_top hf ENNReal.ofReal_ne_top
  · filter_upwards [hp] with x hx
    simpa using ENNReal.tendsto_ofReal
      (((softRadialError_zero (b := b) hx).comp ht).const_mul (exp (-(r x^b))))

end P21481
