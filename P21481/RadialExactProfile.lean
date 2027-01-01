import P21481.NormalizedAlternatives
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

theorem radial_exact_profile [Nontrivial E] {f : E → ℝ} (hc : ConvexOn ℝ univ f)
    (hz : f 0 = 0) {b ω : ℝ} (hb : 0 < b) (hw : 0 < ω)
    (h : RadialEstimate f (b • modelRadial (Module.finrank ℝ E) ω) 0) :
    let d := Module.finrank ℝ E
    f = b • modelRadial d ω ∧ TendstoLocallyUniformly
      (fun R : ℝ => fun x => f (R • x)/sphereMaximum f R)
      (fun x => ‖x‖^(1+1/(d:ℝ))) atTop := by
  intro d
  have heq : f = b • modelRadial d ω := by
    funext x
    by_cases hx : x = 0
    · rw [hx,hz,Pi.smul_apply,smul_eq_mul,modelRadial,norm_zero,
        Real.zero_rpow (by positivity : 1+(d:ℝ)⁻¹ ≠ 0),mul_zero,zero_div,mul_zero]
    obtain ⟨p,hp⟩ := slopes_nonempty isOpen_univ hc (mem_univ x)
    have hu := (le_add_of_nonneg_right (div_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (norm_nonneg _) _))).trans (h x hx p hp)
    rw [div_le_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _),zero_mul] at hu
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hu (abs_nonneg _)))
  refine ⟨heq,?_⟩
  rw [Metric.tendstoLocallyUniformly_iff]
  intro δ hδ x
  refine ⟨univ,univ_mem,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
  intro y _
  obtain ⟨e,he,hm⟩ := scaled_sphere_maximizer (continuousOn_univ.mp (hc.continuousOn isOpen_univ)) R
  have he' : f (R • y)/sphereMaximum f R = ‖y‖^(1+1/(d:ℝ)) := by
    rw [← hm hr,heq]
    simp only [Pi.smul_apply,smul_eq_mul,modelRadial,norm_smul,Real.norm_of_nonneg hr.le,he,
      mul_one,Real.mul_rpow hr.le (norm_nonneg _),one_div]
    have hd : 0 < (d:ℝ) := by exact_mod_cast (Module.finrank_pos (R:=ℝ) (M:=E))
    field_simp
  rw [he',dist_self]
  exact hδ

end P21481
