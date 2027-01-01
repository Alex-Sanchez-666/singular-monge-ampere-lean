import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
open MeasureTheory Set
namespace P21481

theorem plane_fixed_split {f g : ℝ → ℝ} {b t D : ℝ} (hb : 1 ≤ b) (ht : b ≤ t)
    (hi : IntegrableOn f (Ioc 1 t))
    (he : IntegrableOn (fun y => f y-g y) (Ioi b))
    (hd : (∫ y in Ioi b, |f y-g y|) ≤ D) :
    |(∫ y in Ioc 1 t, f y) - (∫ y in Ioc 1 b, f y) - (∫ y in Ioc b t, g y)| ≤ D := by
  have h1 := hi.mono_set (Ioc_subset_Ioc_right ht)
  have h2 := hi.mono_set (Ioc_subset_Ioc_left hb)
  have h3 := he.mono_set (show Ioc b t ⊆ Ioi b from Ioc_subset_Ioi_self)
  have hg : IntegrableOn g (Ioc b t) := by
    apply (h2.sub h3).congr_fun _ measurableSet_Ioc
    intro y _
    simp
  have hu := intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_iff_integrableOn_Ioc_of_le hb |>.mpr h1)
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht |>.mpr h2)
  rw [intervalIntegral.integral_of_le hb,intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_of_le (hb.trans ht)] at hu
  rw [← hu,add_sub_cancel_left,← integral_sub h2 hg,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply le_trans (setIntegral_mono_set he.norm (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall fun _ h => h.1))
  simpa only [Real.norm_eq_abs] using hd
end P21481
