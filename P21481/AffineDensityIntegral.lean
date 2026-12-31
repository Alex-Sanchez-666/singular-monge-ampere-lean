import P21481.VolumeFactor
import Mathlib.MeasureTheory.Function.Jacobian
open MeasureTheory Set
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem affine_density_integral (μ : Measure E) [μ.IsAddHaarMeasure]
    (T : E ≃ₗ[ℝ] E) (x : E) {A : Set E} (ha : MeasurableSet A) (g : E → ℝ≥0∞) :
    (∫⁻ y in (fun z => x + T z) '' A, g y ∂μ) =
      ENNReal.ofReal (volumeFactor T) * ∫⁻ z in A, g (x + T z) ∂μ := by
  let F := fun z => x + T z
  let J := T.toLinearMap.toContinuousLinearMap
  have hd : ∀ z ∈ A, HasFDerivWithinAt F J A z :=
    fun z _ => (J.hasFDerivAt.const_add x).hasFDerivWithinAt
  have hi : InjOn F A := fun _ _ _ _ h => T.injective (add_left_cancel h)
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ ha hd hi g,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

end P21481
