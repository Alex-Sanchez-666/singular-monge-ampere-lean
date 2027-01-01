import P21481.PlaneSlopeMoment
namespace P21481

theorem plane_low_slope_window {P A C : ℝ} (hp : 0 < P) (ha : 0 < A) (hc : 0 ≤ C)
    {q : ℝ → ℝ} (hg : ∀ p, |q p|/(P*A) ≤ C*((P+|p|)/P)*Real.sqrt ((P+|p|)/P))
    (t : ℝ) (ht : 1 ≤ t) (p : ℝ) (h : |p| ≤ 2*(t*P)) :
    |q p| ≤ 9*C*P*A*t^2 := by
  have ht' : 0 < t := by linarith
  have h1 : (P+|p|)/P ≤ 3*t := by
    rw [div_le_iff₀ hp]
    nlinarith
  have h2 : Real.sqrt ((P+|p|)/P) ≤ 3*t :=
    (Real.sqrt_le_iff).mpr ⟨by positivity, h1.trans (by nlinarith)⟩
  apply ((div_le_iff₀ (mul_pos hp ha)).mp (hg p)).trans
  calc
    _ ≤ C*(3*t)*(3*t)*(P*A) := by gcongr
    _ = _ := by ring
end P21481
