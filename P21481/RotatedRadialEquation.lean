import P21481.RotatedInputs
import P21481.ZeroBoundaryConvex
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [MeasurableSpace E] [BorelSpace E]

theorem rotated_radial_equation (μ : Measure E) [μ.IsAddHaarMeasure]
    (R : E ≃ₗᵢ[ℝ] E) {S : Set E} {v : E → ℝ}
    (hv : ∀ A ⊆ S, MeasurableSet A →
      μ (slopeImage S v A) = singularRadialMeasure μ A) :
    ∀ A ⊆ R ⁻¹' S, MeasurableSet A →
      μ (slopeImage (R ⁻¹' S) (v ∘ R) A) = singularRadialMeasure μ A := by
  intro A ha hm
  have hpair (x y : E) : ⟪R.toLinearEquiv y,R.toLinearEquiv x⟫ = 1 * ⟪y,x⟫ := by
    rw [one_mul]
    exact R.inner_map_map y x
  have he : MeasurableEmbedding R := R.toHomeomorph.measurableEmbedding
  have hs (B : Set E) : μ (R '' B) = μ B := by
    have h := he.map_apply (μ:=μ) (R '' B)
    rwa [isometry_haar_map,preimage_image_eq _ R.injective] at h
  have hi : R '' slopeImage (R ⁻¹' S) (v ∘ R) A = slopeImage S v (R '' A) := by
    simpa only [div_one,Function.comp_def] using!
      slopeImage_coord_change R.toLinearEquiv R.toLinearEquiv one_pos hpair S A v
  rw [← hs,hi,hv _ (image_subset_iff.mpr ha) (he.measurableSet_image.mpr hm)]
  have h := he.map_apply (μ:=singularRadialMeasure μ) (R '' A)
  rwa [radial_map_of_haar_map μ R (isometry_haar_map μ R),preimage_image_eq _ R.injective] at h

end P21481
