import P21481.PlanePhiSmallDecay
open MeasureTheory Set Filter
namespace P21481

theorem plane_window_decay {c y P t : ℝ} (hc : 0 < c) (hy : 0 < y) (hp : 0 < P)
    (ht : 0 < t) (hs : Real.sqrt (4*c*y) ≤ P) {p : ℝ}
    (hb : t*P ≤ 2*(P+|p|)) :
    |deriv (fun x => planePhi c P x y) p| ≤ 77952/(t^4*P^2) := by
  apply (plane_phi_small_decay hc hy hp hs p).trans
  have hh := pow_le_pow_left₀ (by positivity) hb 4
  rw [mul_pow,mul_pow] at hh
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith
end P21481
