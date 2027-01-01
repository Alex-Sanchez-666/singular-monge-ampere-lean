import P21481.PlaneMomentLower
open MeasureTheory
namespace P21481

theorem plane_span_bound {q : ℝ → ℝ} {P B : ℝ} (hp : 0 < P) (hm : Monotone q)
    (hc : Continuous q) (hb : 0 < B) (hs : B ≤ q P - q (-P))
    (hg : ∀ p, |q p| ≤ 8*B*((P+|p|)/P)*Real.sqrt ((P+|p|)/P)) :
    B ≤ 324*(P*planeA q P) ∧ P*planeA q P ≤ 768*B := by
  have he (p : ℝ) : |q p|/B ≤ 8*((P+|p|)/P)*Real.sqrt ((P+|p|)/P) := by
    exact (div_le_iff₀ hb).mpr ((hg p).trans_eq (by ring))
  obtain ⟨hi,ha⟩ := plane_slope_moment hp hb (by norm_num : (1:ℝ) ≤ 8) hc.measurable he
  constructor
  · exact hs.trans ((plane_moment_lower hm hp hi).trans_eq (by ring))
  linarith only [(le_div_iff₀ hp).mp ((le_abs_self _).trans ha)]
end P21481
