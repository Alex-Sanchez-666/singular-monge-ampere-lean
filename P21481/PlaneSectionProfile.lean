import P21481.PlaneSectionScale
import P21481.PlaneLocalTransfer
open Filter Topology Real
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem plane_section_profile {f : E → ℝ} {e : E} {c : ℝ}
    (h : TendstoLocallyUniformly (fun R : ℝ => fun x => log R/R^2*f (R • x))
      (fun x => c*⟪x,e⟫^2) atTop) :
    TendstoLocallyUniformly (fun t : ℝ => fun x => f (√(t*log t) • x)/t)
      (fun x => 2*c*⟪x,e⟫^2) atTop := by
  obtain ⟨hr,hl⟩ := plane_section_scale
  let R := fun t : ℝ => √(t*log t)
  have hh : TendstoLocallyUniformly (fun t : ℝ => fun x => log (R t)/(R t)^2*f (R t • x))
      (fun x => c*⟪x,e⟫^2) atTop := by
    intro u hu x
    obtain ⟨s,hs,he⟩ := h u hu x
    exact ⟨s,hs,hr.eventually he⟩
  have hu := (hl.tendstoUniformly_const (α := E)).tendstoLocallyUniformly
  simp_rw [mul_assoc (2:ℝ) c]
  apply (hu.mul₀ hh continuous_const (by fun_prop)).congr_inseparable
  filter_upwards [eventually_gt_atTop 1,hr.eventually (eventually_gt_atTop 1)] with t ht hR
  intro x
  apply Inseparable.of_eq
  have ht' := zero_lt_one.trans ht
  have hp := Real.log_pos ht
  have hq := Real.log_pos hR
  simp only [Pi.mul_apply,R,Real.sq_sqrt (mul_pos ht' hp).le]
  field_simp
  rw [mul_comm (log t) t, mul_div_cancel_left₀ _ hq.ne']
end P21481
