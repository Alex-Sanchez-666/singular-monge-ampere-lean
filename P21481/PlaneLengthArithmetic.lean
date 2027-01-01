import P21481.PlaneSectionScale
open Filter Topology Real
namespace P21481

theorem plane_length_arithmetic {X S : ℝ → ℝ} {C m M : ℝ}
    (hc : 0 < C) (hm : 0 < m) (hM : 0 < M)
    (hl : Tendsto (fun t => X t/√(t/log t)) atTop (𝓝 C))
    (h : ∀ᶠ t in atTop, m*t*log t ≤ S t*(X t)^2 ∧ S t*(X t)^2 ≤ M*t*log t)
    (hs : ∀ t, 0 ≤ S t) :
    ∃ a > (0:ℝ), ∃ b > (0:ℝ), ∀ᶠ t in atTop,
      a*(log t)^2 ≤ S t ∧ S t ≤ b*(log t)^2 := by
  refine ⟨m/(2*C)^2,by positivity,M/(C/2)^2,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 1,h,hl.eventually (lt_mem_nhds (show C/2<C by linarith)),
    hl.eventually (gt_mem_nhds (show C<2*C by linarith))] with t ht hp h1 h2
  have ht' := zero_lt_one.trans ht
  have hg := log_pos ht
  have hr : 0 < √(t/log t) := by positivity
  have h3 := (lt_div_iff₀ hr).mp h1
  have h4 := (div_lt_iff₀ hr).mp h2
  have hu := hp.1.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by exact (show 0 < C/2*√(t/log t) by positivity).le.trans h3.le) h4.le 2) (hs t))
  have hd := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3.le 2) (hs t)).trans hp.2
  rw [mul_pow,Real.sq_sqrt (by positivity),← mul_div_assoc,← mul_div_assoc,le_div_iff₀ hg] at hu
  rw [mul_pow,Real.sq_sqrt (by positivity),← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hg] at hd
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (2*C)^2)]
    apply le_of_mul_le_mul_right _ ht'
    linarith only [hu]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (C/2)^2)]
  apply le_of_mul_le_mul_right _ ht'
  linarith only [hd]
end P21481
