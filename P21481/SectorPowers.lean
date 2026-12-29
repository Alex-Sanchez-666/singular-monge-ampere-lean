import P21481.AxisCounts
import P21481.VolumeFactor
open scoped ENNReal
namespace P21481

theorem sector_powers {d k : ℕ} {v A B c m : ℝ}
    (hv : 0 < v) (hA : 0 < A) (hB : 0 < B) (hc : 0 < c) (hm : 0 < m)
    (h : let R := v^(1/((d+1:ℕ):ℝ))
         ENNReal.ofReal (m*(v/(4*A)*(c*R⁻¹^(k-1)))) ≤ ENNReal.ofReal (B*R^(k-1))) :
    v ≤ 4*A*B/(m*c) * v ^ ((2*(k-1) : ℕ) / ((d:ℝ)+1)) := by
  let R := v^(1/((d+1:ℕ):ℝ))
  have hr : 0 < R := by unfold R; positivity
  change ENNReal.ofReal (m*(v/(4*A)*(c*R⁻¹^(k-1)))) ≤ ENNReal.ofReal (B*R^(k-1)) at h
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity),inv_pow] at hh
  have he : v ^ ((2*(k-1) : ℕ) / ((d:ℝ)+1)) = (R^(k-1))^2 := by
    unfold R
    rw [← pow_mul,← Real.rpow_mul_natCast hv.le,Nat.mul_comm (k-1) 2,
      Nat.cast_add,Nat.cast_one,one_div,mul_comm ((d:ℝ)+1)⁻¹,← div_eq_mul_inv]
  rw [he]
  field_simp at hh ⊢
  linarith
end P21481
