import P21481.PlaneSlopeMoment
open MeasureTheory
namespace P21481

theorem plane_moment_growth {P s A C : ℝ} (hp : 0 < P) (hs : P ≤ s)
    (ha : 0 < A) (hc : 1 ≤ C) {q : ℝ → ℝ} (hq : Measurable q)
    (hg : ∀ p, |q p|/(P*A) ≤ C*((P+|p|)/P)*Real.sqrt ((P+|p|)/P)) :
    |planeA q s| ≤ 96*C*A*Real.sqrt (s/P) := by
  have hs' := hp.trans_le hs
  have hc' := zero_lt_one.trans_le hc
  let B := s*A*Real.sqrt (s/P)
  have hb : 0 < B := by unfold B; positivity
  have h (p : ℝ) : |q p|/B ≤ C*((s+|p|)/s)*Real.sqrt ((s+|p|)/s) := by
    have ht : (P+|p|)/P ≤ (s+|p|)/s*(s/P) := by
      rw [div_mul_div_cancel₀ hs'.ne']
      gcongr
    apply (div_le_iff₀ hb).mpr
    apply ((div_le_iff₀ (mul_pos hp ha)).mp (hg p)).trans
    calc
      _ ≤ C*((s+|p|)/s*(s/P))*Real.sqrt ((s+|p|)/s*(s/P))*(P*A) := by gcongr
      _ = _ := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ (s+|p|)/s)]
        unfold B
        field_simp
  exact (plane_slope_moment hs' hb hc hq h).2.trans_eq (by unfold B; field_simp)
end P21481
