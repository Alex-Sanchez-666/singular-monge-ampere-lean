import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
open Set Filter Topology
namespace P21481

theorem right_gain_sign {H : ℝ → ℝ} {d v r : ℝ}
    (hd : HasDerivWithinAt H d (Ioi v) v) :
    (1 < r*d → ∀ᶠ w in 𝓝[>] v, r * H v - v < r * H w - w) ∧
    (r*d < 1 → ∀ᶠ w in 𝓝[>] v, r * H w - w < r * H v - v) := by
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (show v ∉ Ioi v by simp)).mp hd
  have ht := (tendsto_const_nhds (x := r)).mul hs
  constructor
  · intro h
    filter_upwards [ht.eventually (lt_mem_nhds h),self_mem_nhdsWithin] with w hw hw'
    change 1 < r * slope H v w at hw
    rw [slope_def_field,← mul_div_assoc] at hw
    linarith [(lt_div_iff₀ (sub_pos.mpr (show v < w from hw'))).mp hw]
  intro h
  filter_upwards [ht.eventually (gt_mem_nhds h),self_mem_nhdsWithin] with w hw hw'
  change r * slope H v w < 1 at hw
  rw [slope_def_field,← mul_div_assoc] at hw
  linarith [(div_lt_iff₀ (sub_pos.mpr (show v < w from hw'))).mp hw]

end P21481
