import P21481.SplitChartLimit
import P21481.BodyGain
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

omit [FiniteDimensional ℝ E] in
theorem chart_support_bounds {f : E → ℝ} {t b : ℝ} (hb : 0 < b)
    {A : C(Ioi (0:ℝ), NonemptyCompacts E)} (ha : PhysicalChart f t A)
    (x : E) (v : Ioi (0:ℝ)) :
    let d := diam (sectionAt univ f t)
    let z := b • x
    let G := d*b/t * bodyGain (A v) x 0
    G ≤ f z/t + v.val ∧
    ∀ r : ℝ, r/t < v.val → ∀ y ∈ sectionAt univ f r,
      ⟪y,z⟫ = f z + r → f z/t + r/t ≤ G := by
  intro d z G
  have ht := ha.1
  have hd : 0 < d := ha.2.2.1 _ ht
  have h (y : E) : d*b/t * (⟪d⁻¹ • y,x⟫ - 0) = ⟪y,z⟫ / t := by
    unfold z
    rw [sub_zero,real_inner_smul_left,real_inner_smul_right]
    field_simp
  constructor
  · obtain ⟨w,hw,he⟩ := (bodyGain_greatest (A v) x 0).1
    rw [ha.2.2.2] at hw
    obtain ⟨y,hy,rfl⟩ := mem_smul_set.mp hw
    change ⟪d⁻¹ • y,x⟫ - 0 = _ at he
    unfold G
    rw [← he,h,div_le_iff₀ ht,add_mul,div_mul_cancel₀ _ ht.ne']
    linarith [hy z (mem_univ _)]
  intro r hr y hy he
  have hm : d⁻¹ • y ∈ (A v : Set E) := by
    rw [ha.2.2.2]
    refine ⟨y,sectionAt_mono ?_ hy,rfl⟩
    rw [mul_comm]
    exact ((div_lt_iff₀ ht).mp hr).le
  rw [← add_div,← he,← h]
  exact mul_le_mul_of_nonneg_left ((bodyGain_greatest (A v) x 0).2 ⟨_,hm,rfl⟩)
    (by positivity)

end P21481
