import P21481.WeightedVarianceOfSmoothGlobal
import P21481.GradientHessian
open Metric Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem mean_minimizes_loss {X : Type*} [MeasurableSpace X] (π : Measure X)
    [IsProbabilityMeasure π] {Z : X → E} (hm : AEStronglyMeasurable Z π)
    {R : ℝ} (hb : ∀ᵐ x ∂π, ‖Z x‖ ≤ R) (a : E) :
    (∫⁻ x, ENNReal.ofReal (‖Z x - ∫ y, Z y ∂π‖^2) ∂π) ≤
      ∫⁻ x, ENNReal.ofReal (‖Z x - a‖^2) ∂π := by
  have hi : Integrable Z π := (integrable_const R).mono' hm hb
  have hs : Integrable (fun x => ‖Z x‖^2) π := by
    apply (integrable_const (R^2)).mono' (hm.norm.pow 2)
    filter_upwards [hb] with x hx
    change ‖‖Z x‖^2‖ ≤ R^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  let m := ∫ y, Z y ∂π
  have he (b : E) : (∫⁻ x, ENNReal.ofReal (‖Z x - b‖^2) ∂π) =
      ENNReal.ofReal ((∫ x, ‖Z x‖^2 ∂π) - 2 * ⟪b,m⟫ + ‖b‖^2) := by
    let L := innerSL ℝ b
    have hl : Integrable (fun x => L (Z x)) π := L.integrable_comp hi
    have eq : (fun x => ‖Z x - b‖^2) =
        fun x => ‖Z x‖^2 - 2 * L (Z x) + ‖b‖^2 := by
      funext x
      rw [norm_sub_sq_real,real_inner_comm b (Z x)]
      rfl
    have hi' : Integrable (fun x => ‖Z x - b‖^2) π := by
      rw [eq]
      exact (hs.sub (hl.const_mul 2)).add (integrable_const _)
    rw [← ofReal_integral_eq_lintegral_ofReal hi' (Eventually.of_forall fun _ => sq_nonneg _),
      eq,integral_add (hs.sub' (hl.const_mul 2)) (integrable_const _),
      integral_sub hs (hl.const_mul 2),integral_const_mul,L.integral_comp_comm hi]
    simp [m,L]
  rw [he,he]
  apply ENNReal.ofReal_le_ofReal
  change _ - 2 * ⟪m,m⟫ + ‖m‖^2 ≤ _
  rw [real_inner_self_eq_norm_sq]
  linarith only [norm_sub_sq_real a m,sq_nonneg ‖a-m‖]

end P21481
