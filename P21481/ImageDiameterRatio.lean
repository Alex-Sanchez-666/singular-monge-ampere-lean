import P21481.ImageDiameter
import P21481.Views
open TopologicalSpace Metric Set Filter Topology
open scoped Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


theorem image_of_normalized_body (L : E ≃ₗ[ℝ] E) (K : Set E)
    (B : NonemptyCompacts E) (hb : (B:Set E) = L ⁻¹' K) (a : ℝ) :
    (bodyImage (a • L.toContinuousLinearEquiv.toContinuousLinearMap) B : Set E) = a • K := by
  change (fun x => a • L x) '' (B:Set E) = (fun x : E => a • x) '' K
  rw [← image_image, hb, image_preimage_eq _ L.surjective]

theorem image_diameter_ratio (L : E ≃ₗ[ℝ] E) (K : Set E)
    (B : NonemptyCompacts E) (hb : (B:Set E) = L ⁻¹' K) {l : ℝ} (hl : 0 < l) :
    diam (bodyImage (l⁻¹ • L.toContinuousLinearEquiv.toContinuousLinearMap) B : Set E) =
      diam K / l := by
  rw [image_of_normalized_body L K B hb, diam_smul₀,
    Real.norm_of_nonneg (by positivity), div_eq_mul_inv, mul_comm]

end P21481
