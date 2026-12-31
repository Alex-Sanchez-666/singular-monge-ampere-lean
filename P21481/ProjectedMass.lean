import P21481.ScaleMeasure
import P21481.VolumeFactor
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

open scoped Pointwise

omit [Nontrivial E] in
theorem projected_radial_mass (T D : E ≃ₗ[ℝ] E) {s : ℝ} (hs : 0 < s)
    (hDT : ∀ x, D (T x) = s • x) {A : Set E} (hA : MeasurableSet A) :
    singularRadialMeasure μ (T '' A) =
      ENNReal.ofReal s * (singularRadialMeasure μ).map D A := by
  have hm : Measurable D := D.toContinuousLinearEquiv.continuous.measurable
  have he : T '' A = s • (D ⁻¹' A) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine mem_smul_set.mpr ⟨D.symm x,by simpa using hx, D.injective ?_⟩
      rw [map_smul,D.apply_symm_apply,hDT]
    · intro hz
      obtain ⟨y,hy,rfl⟩ := mem_smul_set.mp hz
      exact ⟨D y,hy,D.injective (by rw [hDT,map_smul])⟩
  rw [he,Measure.map_apply hm hA,radial_smul μ hs (hm hA)]

omit [Nontrivial E] in
theorem projected_slope_measure (T L : E ≃ₗ[ℝ] E) {t : ℝ} (ht : 0 < t)
    (hpair : ∀ x y, ⟪L y,T x⟫ = t * ⟪y,x⟫)
    (u : E → ℝ) (ν : Measure E)
    (hν : ∀ A : Set E, MeasurableSet A → ν A = μ (slopeImage univ u A))
    {A : Set E} (hA : MeasurableSet A) :
    μ (slopeImage univ (fun z => u (T z) / t) A) =
      ((ENNReal.ofReal (volumeFactor L))⁻¹ • ν.map T.symm) A := by
  have hm : MeasurableSet (T '' A) := T.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hA
  have he : T.symm ⁻¹' A = T '' A := by
    ext x
    exact ⟨fun h => ⟨T.symm x,h,T.apply_symm_apply x⟩,by rintro ⟨y,hy,rfl⟩; simpa using hy⟩
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply
    (show Measurable T.symm from T.symm.toContinuousLinearEquiv.continuous.measurable) hA,he,hν _ hm,
    slope_volume_transform μ T L ht hpair,preimage_univ,← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (volumeFactor_pos L)).ne'
      ENNReal.ofReal_ne_top,one_mul]
end P21481
