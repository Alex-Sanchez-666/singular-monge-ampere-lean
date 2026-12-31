import Mathlib.MeasureTheory.Integral.Gamma
open Real Set MeasureTheory Filter
open scoped ENNReal
namespace P21481


theorem lintegral_rpow_exp_neg {b q : ℝ} (hb : 0 < b) (hq : -1 < q) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ q * exp (-(t ^ b))) ∂volume =
      ENNReal.ofReal ((1 / b) * Real.Gamma ((q + 1) / b)) := by
  have hi := integral_rpow_mul_exp_neg_rpow hb hq
  have hp : 0 < (1 / b) * Real.Gamma ((q + 1) / b) :=
    mul_pos (by positivity) (Real.Gamma_pos_of_pos (div_pos (by linarith) hb))
  have hf : Integrable (fun t : ℝ => t ^ q * exp (-(t ^ b))) (volume.restrict (Ioi 0)) := by
    by_contra hn
    exact hp.ne' (hi.symm.trans (integral_undef hn))
  rw [← hi,ofReal_integral_eq_lintegral_ofReal hf]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := mem_Ioi.mp ht
  positivity

end P21481
