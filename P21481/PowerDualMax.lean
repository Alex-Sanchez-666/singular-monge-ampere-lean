import P21481.SupportHessianSphere
import P21481.BallSupport
open TopologicalSpace Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481

theorem power_dual_max {d : ℕ} (hd : 0 < d) {a b h : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (he : h = (d+1:ℝ) * a^d) :
    b * h - b^(d+1) ≤ a * h - a^(d+1) := by
  cases d with
  | zero => omega
  | succ n =>
    have hl := ball_power_support n ha.le hb
    have hp : 0 < (n:ℝ)+2 := by positivity
    rw [le_div_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne'] at hl
    rw [he]
    push_cast
    linarith

end P21481
