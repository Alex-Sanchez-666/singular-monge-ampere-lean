import P21481.ScaledSphereMaximizer
import P21481.GrowthOfPowerLimit
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

theorem rescale_sphere_max [Nontrivial E] {f : E → ℝ} (hf : Continuous f)
    {b R : ℝ} (hb : 0 < b) (hr : 0 < R) :
    sphereMaximum (b • f) R = b * sphereMaximum f R := by
  obtain ⟨e,he⟩ := exists_norm_eq E zero_le_one
  have hm : R • e ∈ sphere (0:E) R := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg hr.le,he,mul_one]
  obtain ⟨z,hz,hmax⟩ := (isCompact_sphere (0:E) R).exists_isMaxOn ⟨_,hm⟩ hf.continuousOn
  have h1 : IsGreatest (f '' sphere (0:E) R) (f z) :=
    ⟨⟨z,hz,rfl⟩,by rintro _ ⟨x,hx,rfl⟩; exact hmax hx⟩
  have h2 : IsGreatest ((b • f) '' sphere (0:E) R) (b * f z) :=
    ⟨⟨z,hz,rfl⟩,by rintro _ ⟨x,hx,rfl⟩; exact mul_le_mul_of_nonneg_left (hmax hx) hb.le⟩
  rw [sphereMaximum,sphereMaximum,h1.csSup_eq,h2.csSup_eq]

theorem rescale_log_limit {M : ℝ → ℝ} {b q : ℝ} (hb : 0 < b) (hq : 0 < q)
    (hl : Tendsto (fun R => Real.log (M R) / Real.log R) atTop (𝓝 q)) :
    Tendsto (fun R => Real.log (b * M R) / Real.log R) atTop (𝓝 q) := by
  have h := ((tendsto_const_nhds (x:=Real.log b)).mul Real.tendsto_log_atTop.inv_tendsto_atTop).add hl
  rw [mul_zero,zero_add] at h
  refine h.congr' ?_
  filter_upwards [hl.eventually (lt_mem_nhds hq)] with R hr
  have hn : M R ≠ 0 := by intro he; simp [he] at hr
  change Real.log b * (Real.log R)⁻¹ + Real.log (M R) / Real.log R = _
  rw [Real.log_mul hb.ne' hn,add_div,← div_eq_mul_inv]

end P21481
