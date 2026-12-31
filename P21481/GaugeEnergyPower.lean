import Mathlib.MeasureTheory.Integral.Gamma
open Real Set MeasureTheory Filter
open scoped ENNReal
namespace P21481


theorem gauge_energy_power {d : ℕ} {b t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    t ^ (d-1) * exp (-(t ^ b)) * (1 / (b * t ^ b)) =
      (t ^ ((d:ℝ) - b - 1) * exp (-(t ^ b))) / b := by
  rw [show (d:ℝ) - b - 1 = ((d-1:ℕ):ℝ) - b by
    rw [Nat.cast_sub hd,Nat.cast_one]; ring,
    Real.rpow_sub ht,Real.rpow_natCast]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end P21481
