import P21481.ProfileLongSubsequence
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

theorem sphere_maximum_limit {f : E → ℝ} (hc : Continuous f)
    {p c : ℝ} {H : E → ℝ} (hl : TendstoLocallyUniformly
      (fun R : ℝ => fun x => f (R • x)/R^p) H atTop)
    (hm : IsGreatest (H '' sphere (0:E) 1) c) :
    Tendsto (fun R : ℝ => sphereMaximum f R / R^p) atTop (𝓝 c) := by
  obtain ⟨e,he,heq⟩ := hm.1
  have hu := tendstoLocallyUniformly_iff_forall_isCompact.mp hl _ (isCompact_sphere (0:E) 1)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop 0,Metric.tendstoUniformlyOn_iff.mp hu ε hε] with R hr h
  have her : R • e ∈ sphere (0:E) R := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg hr.le,
      mem_sphere_zero_iff_norm.mp he,mul_one]
  obtain ⟨z,hz,hmax⟩ := (isCompact_sphere (0:E) R).exists_isMaxOn ⟨_,her⟩ hc.continuousOn
  have hmax' : IsGreatest (f '' sphere (0:E) R) (f z) :=
    ⟨⟨z,hz,rfl⟩,by rintro _ ⟨x,hx,rfl⟩; exact hmax hx⟩
  have hy : R⁻¹ • z ∈ sphere (0:E) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,
      mem_sphere_zero_iff_norm.mp hz,inv_mul_cancel₀ hr.ne']
  have h1 := h _ hy
  have h2 := h _ he
  simp only [Real.dist_eq,smul_inv_smul₀ hr.ne',heq,abs_lt] at h1 h2
  have h3 : H (R⁻¹ • z) ≤ c := hm.2 (mem_image_of_mem _ hy)
  have h4 : f (R • e)/R^p ≤ f z/R^p :=
    div_le_div_of_nonneg_right (hmax her) (Real.rpow_nonneg hr.le _)
  rw [sphereMaximum,hmax'.csSup_eq,Real.dist_eq,abs_lt]
  constructor <;> linarith

end P21481
