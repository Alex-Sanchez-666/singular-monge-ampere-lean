import P21481.HomogeneousPairAE
import P21481.PolarUnit
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481

theorem secant_error_scale {s t e a u v w : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hu' : u ≤ s) (hv' : v ≤ 2*s) (hw' : w ≤ t*s)
    (he : t*s*e ≤ t^2 * (u^2 + v^2) + a * w^2 / 2) :
    e ≤ (5 + a/2) * t * s := by
  apply le_of_mul_le_mul_left _ (mul_pos ht hs)
  refine he.trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (add_le_add
    (pow_le_pow_left₀ hu hu' 2) (pow_le_pow_left₀ hv hv' 2)) (sq_nonneg t)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw hw' 2) ha
  linarith only [h₁,h₂]

end P21481
