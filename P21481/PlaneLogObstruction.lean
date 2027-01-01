import P21481.PlaneSectionScale
open Filter Topology Real
namespace P21481

theorem plane_log_obstruction {d : ℝ → ℝ} {D A C : ℝ} (hD : 0 < D)
    (hA : 0 < A) (hC : 0 < C)
    (hl : Tendsto (fun t => d t / √(t/log t)) atTop (𝓝 C))
    (hv : ∀ᶠ t in atTop, 0 < d t → D*(t/d t) ≤ A*d t) : False := by
  obtain ⟨t,ht,h1,h2,h3,h4⟩ := ((eventually_gt_atTop (1:ℝ)).and
    ((hl.eventually (lt_mem_nhds hC)).and
    ((hl.eventually (gt_mem_nhds (show C < C+1 by linarith))).and
    (hv.and (Real.tendsto_log_atTop.eventually (eventually_gt_atTop (A*(C+1)^2/D))))))).exists
  have ht' := zero_lt_one.trans ht
  have hp := Real.log_pos ht
  have hs : 0 < √(t/log t) := by positivity
  have hd : 0 < d t := by simpa using (lt_div_iff₀ hs).mp h1
  have hv' := (div_le_iff₀ hd).mp (show D*t/d t ≤ A*d t by rw [mul_div_assoc]; exact h3 hd)
  have hb := pow_le_pow_left₀ hd.le ((div_lt_iff₀ hs).mp h2).le 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at hb
  have hm := mul_le_mul_of_nonneg_left hb hA.le
  rw [← mul_assoc,← mul_div_assoc] at hm
  have hh := (le_div_iff₀ hp).mp hm
  have he := (div_lt_iff₀ hD).mp h4
  linarith only [mul_le_mul_of_nonneg_right hv' hp.le,hh,mul_lt_mul_of_pos_right he ht']
end P21481
