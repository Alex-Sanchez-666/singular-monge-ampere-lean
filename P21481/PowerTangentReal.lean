import P21481.AngularInverseAE
import P21481.RadialTrace
import P21481.GaugeUpdateEnergy
import P21481.SupportHessianSphere
import P21481.BallSupport
open TopologicalSpace Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem power_tangent_real {b t s : ℝ} (hb : 1 ≤ b) (ht : 0 < t) (hs : 0 ≤ s) :
    t^b + b * t^(b-1) * (s-t) ≤ s^b := by
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ s/t - 1 by linarith [div_nonneg hs ht.le]) hb
  rw [show 1 + (s/t-1) = s/t by ring,Real.div_rpow hs ht.le,
    le_div_iff₀ (Real.rpow_pos_of_pos ht b)] at h
  refine le_trans (le_of_eq ?_) h
  rw [Real.rpow_sub ht,Real.rpow_one]
  field_simp

theorem power_slope_real {b : ℝ} (hb : 1 ≤ b) {D : Set E} {g : E → ℝ}
    (hn : ∀ z ∈ D, 0 ≤ g z) {y p : E} (hy : 0 < g y) (hp : p ∈ slopes D g y) :
    (b * g y^(b-1)) • p ∈ slopes D (fun z => g z ^ b) y := by
  intro z hz
  dsimp only
  rw [real_inner_smul_left]
  refine le_trans ?_ (power_tangent_real hb hy (hn z hz))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (le_sub_iff_add_le'.mpr (hp _ hz)) (by have : 0 < b := zero_lt_one.trans_le hb; positivity))

end P21481
