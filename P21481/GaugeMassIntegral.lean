import P21481.GaugeMass
import P21481.LintegralRpowExpNeg
import P21481.GaugeEnergyPower
import Mathlib.MeasureTheory.Integral.Gamma
open Real Set MeasureTheory Filter
open scoped ENNReal
namespace P21481


theorem gauge_mass_integral {d : ℕ} {b : ℝ} (hd : 0 < d) (hb : 0 < b) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t^(d-1)) * ENNReal.ofReal (exp (-(t^b))) ∂volume) =
      ENNReal.ofReal (gaugeMass d b) := by
  have he := lintegral_rpow_exp_neg hb (q := ((d-1:ℕ):ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) (d-1)])
  rw [show ((d-1:ℕ):ℝ) + 1 = d by rw [Nat.cast_sub hd,Nat.cast_one]; ring] at he
  refine Eq.trans ?_ he
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := mem_Ioi.mp ht
  rw [Real.rpow_natCast,ENNReal.ofReal_mul (by positivity)]

theorem gauge_energy_integral {d : ℕ} {b : ℝ} (hb : 0 < b) (h : b < d) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t^(d-1)) *
      ENNReal.ofReal (exp (-(t^b)) * (1 / (b * t^b))) ∂volume) =
      ENNReal.ofReal (gaugeMass d b / ((d:ℝ)-b)) := by
  have hd : 0 < d := by exact_mod_cast hb.trans h
  have he := lintegral_rpow_exp_neg hb (q := (d:ℝ)-b-1) (by linarith)
  rw [sub_add_cancel] at he
  rw [← gaugeMass_step hb h,div_eq_mul_inv (1 / b * _) b,
    ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (div_pos (sub_pos.mpr h) hb)).le),← he,
    ← lintegral_mul_const _ (by fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := mem_Ioi.mp ht
  rw [← ENNReal.ofReal_mul (by positivity),← mul_assoc,gauge_energy_power hd ht',
    div_eq_mul_inv,ENNReal.ofReal_mul (by positivity)]

end P21481
