import P21481.PlaneSectionCeiling
open Set Metric Filter Topology Real
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ}

theorem plane_section_upper_limit [FiniteDimensional ℝ E] {e : E} (he : ‖e‖ = 1)
    {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (ha' : 2*c*a^2 = 1)
    (h : TendstoLocallyUniformly (fun t : ℝ => fun x => f (√(t*log t) • x)/t)
      (fun x => 2*c*⟪x,e⟫^2) atTop) {b : ℝ} (hb : 4/a < b) :
    ∀ᶠ t in atTop, diam (sectionAt univ f t)/√(t/log t) < b := by
  have hb' := (div_lt_iff₀ ha).mp hb
  let ε := (b*a-4)/4
  have hε : 0 < ε := by unfold ε; linarith
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_sphere (0:E) a)).mp h.tendstoLocallyUniformlyOn
  filter_upwards [eventually_gt_atTop 1,Metric.tendstoUniformlyOn_iff.mp hu ε hε] with t ht hu'
  refine lt_of_le_of_lt (plane_section_ceiling ht ha (by positivity : 0 ≤ 1+ε) ?_) ?_
  · intro x hx
    have hh := hu' x (by simpa [mem_sphere] using hx)
    rw [Real.dist_eq] at hh
    have hi := abs_real_inner_le_norm x e
    rw [hx,he,mul_one] at hi
    have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hi 2)
      (show 0 ≤ 2*c by positivity)
    rw [sq_abs,ha'] at hq
    linarith [(abs_lt.mp hh).1,(abs_lt.mp hh).2]
  apply (div_lt_iff₀ ha).mpr
  unfold ε
  linarith
end P21481
