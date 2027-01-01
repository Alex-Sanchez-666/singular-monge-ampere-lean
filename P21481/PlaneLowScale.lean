import P21481.PlaneLowSlopeWindow
namespace P21481

theorem plane_low_scale {P H A : ℝ} (hp : 1 ≤ P) (hh : 0 < H)
    (hl : 1 ≤ A^8*P) (hu : H^2 ≤ P^3) :
    H ≤ P^2 ∧ P ≤ (A*P/Real.sqrt H)^8 := by
  have hp' := zero_lt_one.trans_le hp
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (sq_nonneg P)
    exact hu.trans (by rw [← pow_mul]; exact pow_le_pow_right₀ hp (by decide))
  rw [div_pow,mul_pow,(show Real.sqrt H ^ 8 = (H^2)^2 by
    rw [show (8:ℕ) = 2*4 by decide,pow_mul,Real.sq_sqrt hh.le]; ring),
    le_div_iff₀ (by positivity)]
  calc
    _ ≤ P*(P^3)^2 := by gcongr
    _ = 1*P^7 := by ring
    _ ≤ A^8*P*P^7 := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by ring
end P21481
