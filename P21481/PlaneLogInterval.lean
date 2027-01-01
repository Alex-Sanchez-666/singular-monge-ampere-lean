import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open MeasureTheory Set Filter
namespace P21481

theorem plane_log_interval {a b A D : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (hi : IntegrableOn (fun y => (f y-A)/y) (Ioc 0 b))
    (he : (∫ y in Ioc 0 b, |(f y-A)/y|) ≤ D) :
    IntegrableOn (fun y => f y/y) (Ioc a b) ∧
    |(∫ y in Ioc a b, f y/y) - A*Real.log (b/a)| ≤ D := by
  have hb := ha.trans_le hab
  have hs : Ioc a b ⊆ Ioc 0 b := Ioc_subset_Ioc_left ha.le
  have hc : ContinuousOn (fun y : ℝ => A*y⁻¹) (Icc a b) :=
    continuousOn_const.mul (continuousOn_id.inv₀ fun y hy => (ha.trans_le hy.1).ne')
  have hj : IntegrableOn (fun y : ℝ => A*y⁻¹) (Ioc a b) :=
    (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hd := hi.mono_set hs
  have hf : IntegrableOn (fun y => f y/y) (Ioc a b) := by
    apply (hd.add hj).congr_fun _ measurableSet_Ioc
    intro y _
    simp only [Pi.add_apply,div_eq_mul_inv,sub_mul,sub_add_cancel]
  refine ⟨hf,?_⟩
  rw [← integral_inv_of_pos ha hb,intervalIntegral.integral_of_le hab,
    ← integral_const_mul,← integral_sub hf hj,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  simp_rw [← div_eq_mul_inv,← sub_div]
  apply le_trans (setIntegral_mono_set hi.norm (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ h => hs h))
  simpa only [Real.norm_eq_abs] using he
end P21481
