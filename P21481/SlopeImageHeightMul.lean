import P21481.Restriction
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem slope_image_height_mul (D A : Set E) (v : E → ℝ) {a : ℝ} (ha : 0 < a) :
    slopeImage D (fun z => a*v z) A = a • slopeImage D v A := by
  ext y
  constructor
  · rintro ⟨x,hx,hy⟩
    refine ⟨a⁻¹ • y,⟨x,hx,?_⟩,smul_inv_smul₀ ha.ne' y⟩
    intro z hz
    rw [real_inner_smul_left]
    apply le_of_mul_le_mul_left _ ha
    rw [mul_add,mul_inv_cancel_left₀ ha.ne']
    exact hy z hz
  · rintro ⟨p,⟨x,hx,hp⟩,rfl⟩
    refine ⟨x,hx,?_⟩
    intro z hz
    rw [real_inner_smul_left,← mul_add]
    exact mul_le_mul_of_nonneg_left (hp z hz) ha.le

theorem slope_image_height_mass [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (D A : Set E) (v : E → ℝ) {a : ℝ} (ha : 0 < a) :
    μ (slopeImage D (fun z => a*v z) A) =
      ENNReal.ofReal (a^Module.finrank ℝ E) * μ (slopeImage D v A) := by
  rw [slope_image_height_mul D A v ha,μ.addHaar_smul_of_nonneg ha.le]

end P21481
