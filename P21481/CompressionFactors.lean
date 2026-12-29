import P21481.RadialCompression
open scoped ENNReal
namespace P21481

theorem compression_factors {m m' V V' : ℝ≥0∞} {c C J q : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hj : 0 < J) (hq : 0 < q)
    (hm : 0 < m) (hf : m ≠ ∞)
    (hl : ENNReal.ofReal c * m' ≤ V') (hu : V ≤ ENNReal.ofReal C * m)
    (hs : ENNReal.ofReal J * V' ≤ V)
    (hr : ENNReal.ofReal J * (ENNReal.ofReal q * m) ≤ m') :
    c * J^2 * q ≤ C := by
  have hi := (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hr (show 0 ≤ ENNReal.ofReal c from bot_le)).trans hl)
    (show 0 ≤ ENNReal.ofReal J from bot_le)).trans (hs.trans hu)
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) hi
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le,ENNReal.toReal_ofReal hC.le,
    ENNReal.toReal_ofReal hj.le,ENNReal.toReal_ofReal hq.le] at he
  apply le_of_mul_le_mul_right _ (ENNReal.toReal_pos hm.ne' hf)
  linarith

theorem compression_power {d n : ℕ} (hd : 1 ≤ d) {c C η l : ℝ}
    (hC : 0 < C) (he : 0 < η) (hl : 0 < l)
    (h : c * (η^d * l^n)^2 * (2*η*l)^(1-(d:ℝ)) ≤ C) :
    (c * (η^d)^2 / (C*(2*η)^(d-1))) * l^(2*n) ≤ l^(d-1) := by
  have hh : 1-(d:ℝ) = -((d-1:ℕ):ℝ) := by rw [Nat.cast_sub hd]; push_cast; ring
  rw [hh,Real.rpow_neg (by positivity),Real.rpow_natCast,← div_eq_mul_inv,
    div_le_iff₀ (by positivity),mul_pow (2*η),mul_pow (η^d)] at h
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm 2 n,pow_mul]
  linarith
end P21481
