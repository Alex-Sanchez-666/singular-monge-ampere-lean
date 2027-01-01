import P21481.ChartConjugateLimit
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

theorem chart_small_bound {f : E → ℝ} (hc : ConvexOn ℝ univ f)
    (hn : ∀ x, 0 ≤ f x) (hz : f 0 = 0)
    {t : ℝ} (ht : 0 < t) {z : E}
    (hb : diam (sectionAt univ f t) * ‖z‖ ≤ t) :
    f z / t ∈ Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (hn z) ht.le,(div_le_iff₀ ht).mpr ?_⟩
  rw [one_mul]
  have h (y) (hy : y ∈ sectionAt univ f t) : ⟪y,z⟫ ≤ t := by
    have hk := sectionAt_isCompact (u:=f) one_pos ht.le (subset_univ _)
      ((hc.continuousOn isOpen_univ).mono (subset_univ _))
    have h0 : (0:E) ∈ sectionAt univ f t := by
      intro x _
      rw [inner_zero_left]
      linarith [hn x]
    have hd := dist_le_diam_of_mem hk.isBounded hy h0
    rw [dist_zero_right] at hd
    exact (real_inner_le_norm y z).trans ((mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans hb)
  obtain ⟨r,hr,y,hy,he⟩ := slope_contact_height hc hn hz z
  rcases le_total r t with hl|hl
  · linarith [h y (sectionAt_mono hl hy),hr.1]
  have hh : 1 ≤ r/t := (one_le_div ht).mpr hl
  rw [← div_mul_cancel₀ r ht.ne'] at hy
  obtain ⟨w,hw,rfl⟩ := mem_smul_set.mp (sectionAt_subset_smul (fun x _ => hn x) hh hy)
  rw [real_inner_smul_left] at he
  have hi := mul_le_mul_of_nonneg_left (h w hw) (div_nonneg hr.1 ht.le)
  rw [div_mul_cancel₀ _ ht.ne'] at hi
  linarith

end P21481
