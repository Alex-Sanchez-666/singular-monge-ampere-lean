import P21481.PlaneSectionLowerLimit
import P21481.PlaneSectionUpperLimit
open Set Metric Filter Topology Real
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ}

theorem plane_exact_diameter [FiniteDimensional ℝ E]
    (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f) (hn : ∀ x, 0 ≤ f x)
    {e : E} (he : ‖e‖ = 1) {c : ℝ} (hp : 0 < c)
    (h : TendstoLocallyUniformly (fun R : ℝ => fun x => log R/R^2*f (R • x))
      (fun x => c*⟪x,e⟫^2) atTop) :
    Tendsto (fun t => diam (sectionAt univ f t)/√(t/log t)) atTop (𝓝 (4*√(2*c))) := by
  let a := (√(2*c))⁻¹
  have ha : 0 < a := by unfold a; positivity
  have ha' : 2*c*a^2 = 1 := by
    unfold a
    rw [inv_pow,Real.sq_sqrt (by positivity),mul_inv_cancel₀ (by positivity)]
  have hu := plane_section_profile h
  have hl (s : ℝ) : Tendsto (fun t : ℝ => f (√(t*log t) • s • a • e)/t)
      atTop (𝓝 (s^2)) := by
    have heq : 2*c*⟪s • a • e,e⟫^2 = s^2 := by
      rw [real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,he]
      calc
        _ = 2*c*a^2*s^2 := by ring
        _ = _ := by rw [ha',one_mul]
    rw [← heq]
    exact hu.tendstoLocallyUniformlyOn.tendsto_at (mem_univ _)
  rw [show 4*√(2*c) = 4/a by simp [a,div_eq_mul_inv]]
  refine tendsto_order.2 ⟨fun _ hb => ?_,fun _ hb => ?_⟩
  · exact plane_section_lower_limit hc hd hn (a • e) ha
      (by rw [norm_smul,he,Real.norm_of_nonneg ha.le,mul_one]) hl hb
  exact plane_section_upper_limit he hp ha ha' hu hb
end P21481
