import P21481.MixedEnergyBounds
namespace P21481

theorem energy_transfer {u t r s h c C M : ℝ}
    (hC : 0 < C) (hM : 0 ≤ M)
    (hu : 0 ≤ u) (ht : 0 ≤ t) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hp : u ≤ 2*t+2*M*s) (hl : c*t ≤ h) (hh : h ≤ C*t) :
    min 1 c * (t+(r+s)) ≤ u+r+s+h ∧
      u+r+s+h ≤ (3+2*M+C)*(t+(r+s)) := by
  constructor
  · rw [mul_add]
    linarith [mul_le_mul_of_nonneg_right (min_le_right 1 c) ht,
      mul_le_mul_of_nonneg_right (min_le_left 1 c) (add_nonneg hr hs)]
  linarith [mul_nonneg hM ht,mul_nonneg hM hr,mul_nonneg hC.le hr,mul_nonneg hC.le hs]
end P21481
