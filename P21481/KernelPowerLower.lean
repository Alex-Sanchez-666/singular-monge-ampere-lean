import P21481.EdgeJet
import Mathlib.Tactic.Linarith
namespace P21481

theorem kernel_power_lower {β u p q L : ℝ} (hb : 0 < β) (hu : 0 < u) (hu' : u ≤ 1)
    (hl : 0 ≤ L) (hq : L ≤ q) :
    β*L ≤ (-q)*(-β)*u^(-β-1) + (-p)*(-β)*((-p)*(-β-1)*u^(-β-1-1)) := by
  have h1 : 1 ≤ u^(-β-1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu hu' (by linarith)
  have h2 := mul_le_mul_of_nonneg_left hq hb.le
  have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hb.le (hl.trans hq))
  linarith only [h2,h3,show 0 ≤ p^2*β*(β+1)*u^(-β-1-1) by positivity]
end P21481
