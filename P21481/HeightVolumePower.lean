import P21481.RadialBounds
namespace P21481

theorem height_volume_power {d : ℕ} {V P W t c : ℝ}
    (ht : 0 < t) (hc : 0 < c) (hV : 0 < V)
    (hl : c ≤ P/V) (hm : P^d ≤ W) (he : V*W = t^d) :
    V ≤ (c⁻¹ ^ d) ^ (1 / ((d+1:ℕ):ℝ)) * t ^ ((d:ℝ) / ((d+1:ℕ):ℝ)) := by
  have hh := pow_le_pow_left₀ (mul_pos hc hV).le ((le_div_iff₀ hV).mp hl) d
  have h := (mul_le_mul_of_nonneg_left (hh.trans hm) hV.le).trans_eq he
  rw [mul_pow,mul_left_comm,← pow_succ'] at h
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero d) (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity : 0 ≤ c⁻¹ ^ d),
    one_div_mul_cancel (by positivity),Real.rpow_one,← Real.rpow_mul_natCast ht.le,
    div_mul_cancel₀ _ (by positivity),Real.rpow_natCast,inv_pow,le_inv_mul_iff₀ (by positivity)]
  exact h
end P21481
