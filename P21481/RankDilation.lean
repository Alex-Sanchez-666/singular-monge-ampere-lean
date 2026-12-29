import P21481.ScaleMeasure
open scoped Pointwise

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem rank_dilation (T : E ≃ₗ[ℝ] E) {r : ℝ} (hr : 0 < r) {G : Set E}
    (hm : MeasurableSet G) :
    singularRadialMeasure μ (T '' (r • G)) =
      ENNReal.ofReal r * singularRadialMeasure μ (T '' G) := by
  have h : T '' (r • G) = r • (T '' G) := by
    ext x
    constructor
    · rintro ⟨_,hy,rfl⟩
      obtain ⟨y,hG,rfl⟩ := mem_smul_set.mp hy
      exact mem_smul_set.mpr ⟨T y,⟨y,hG,rfl⟩,(map_smul T r y).symm⟩
    intro hx
    obtain ⟨_,⟨y,hy,rfl⟩,rfl⟩ := mem_smul_set.mp hx
    exact ⟨_,mem_smul_set.mpr ⟨y,hy,rfl⟩,map_smul T r y⟩
  rw [h]
  exact radial_smul μ hr
    (T.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hm)

theorem rank_ball_dilation (T : E ≃ₗ[ℝ] E) {r : ℝ} (hr : 0 < r) :
    singularRadialMeasure μ (T '' ball (0:E) r) =
      ENNReal.ofReal r * singularRadialMeasure μ (T '' ball (0:E) 1) := by
  have h : r • ball (0:E) 1 = ball (0:E) r := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_smul_set.mp hx
      rw [mem_ball,dist_zero_right] at hy ⊢
      rw [norm_smul,Real.norm_of_nonneg hr.le]
      exact mul_lt_of_lt_one_right hr hy
    intro hx
    rw [mem_ball,dist_zero_right] at hx
    apply mem_smul_set.mpr
    refine ⟨r⁻¹ • x,?_,smul_inv_smul₀ hr.ne' x⟩
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,
      inv_mul_lt_iff₀ hr,mul_one]
    exact hx
  rw [← h,rank_dilation μ T hr measurableSet_ball]
end P21481
