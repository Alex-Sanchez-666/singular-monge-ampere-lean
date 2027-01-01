import P21481.LeastProjectedFull
import P21481.LateFamilyNonempty
import P21481.IntegratedVolumeLimit
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped ENNReal Pointwise

theorem normalized_volume_small {a t V ε : ℝ} (d : ℕ) (ha : 0 < a) (ht : 0 < t)
    (hv : 0 ≤ V) (he : 0 < ε) (hl : t / a ≤ 2 * V)
    (hu : V ≤ ε * t^(1 - ((d:ℝ)+1)⁻¹)) :
    (a⁻¹)^d * V ≤ (2*ε)^d * ε := by
  let b := ((d:ℝ)+1)⁻¹
  have hb : t^(1-b) = t/t^b := by rw [Real.rpow_sub ht,Real.rpow_one]
  have hi : a⁻¹ ≤ (2*ε)/t^b := by
    apply le_of_mul_le_mul_left _ ht
    rw [← div_eq_mul_inv]
    refine hl.trans ((mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
    rw [hb]
    ring
  have hk : (t^b)^d = t^(1-b) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul ht.le]
    congr 1
    unfold b
    field_simp
    ring
  refine (mul_le_mul (pow_le_pow_left₀ (inv_pos.mpr ha).le hi d) hu hv (by positivity)).trans_eq ?_
  rw [div_pow,hk]
  change _ / t^(1-b) * (ε * t^(1-b)) = _
  field_simp

end P21481
