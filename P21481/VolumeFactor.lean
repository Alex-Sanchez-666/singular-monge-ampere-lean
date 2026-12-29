import P21481.Coordinates
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

noncomputable def volumeFactor (L : E ≃ₗ[ℝ] E) : ℝ :=
  |LinearMap.det (L : E →ₗ[ℝ] E)|

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem volumeFactor_pos (L : E ≃ₗ[ℝ] E) : 0 < volumeFactor L :=
  abs_pos.mpr (LinearEquiv.isUnit_det' L).ne_zero

theorem slope_volume_transform (T L : E ≃ₗ[ℝ] E) {t : ℝ} (ht : 0 < t)
    (hpair : ∀ x y : E, ⟪L y,T x⟫ = t * ⟪y,x⟫)
    (D A : Set E) (u : E → ℝ) :
    μ (slopeImage D u (T '' A)) =
      ENNReal.ofReal (volumeFactor L) *
        μ (slopeImage (T ⁻¹' D) (fun z => u (T z) / t) A) := by
  rw [← slopeImage_coord_change T L ht hpair]
  exact μ.addHaar_image_linearMap (L : E →ₗ[ℝ] E) _

theorem scaled_slope_measure (L : E ≃ₗ[ℝ] E) (A : Set E) :
    μ (L '' A) = ENNReal.ofReal (volumeFactor L) * μ A :=
  μ.addHaar_image_linearMap (L : E →ₗ[ℝ] E) A
end P21481
