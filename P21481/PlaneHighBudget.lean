import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory Set Filter
namespace P21481

theorem plane_high_budget {Y M : ℝ} (hy : 1 ≤ Y) {f : ℝ × ℝ → ℝ}
    (hm : AEStronglyMeasurable f ((volume.restrict (Ioi Y)).prod volume))
    (hb : ∀ y ∈ Ioi Y, Integrable (fun p => f (y,p)) ∧
      (∫ p, |f (y,p)|) ≤ M*y^(-(25:ℝ)/24)) (hM : 0 < M) :
    Integrable f ((volume.restrict (Ioi Y)).prod volume) ∧
    (∫ z, |f z| ∂((volume.restrict (Ioi Y)).prod volume)) ≤ 24*M := by
  have h0 := zero_lt_one.trans_le hy
  have h : -(25:ℝ)/24 < -1 := by norm_num
  have hi := (integrableOn_Ioi_rpow_of_lt h h0).const_mul M
  have he : ∀ᵐ y ∂volume.restrict (Ioi Y), ‖∫ p, ‖f (y,p)‖‖ ≤ M*y^(-(25:ℝ)/24) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy'
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simpa only [Real.norm_eq_abs] using (hb y hy').2
  have hf : Integrable f ((volume.restrict (Ioi Y)).prod volume) := by
    rw [integrable_prod_iff hm]
    refine ⟨?_,hi.mono' hm.norm.integral_prod_right' he⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy'
    exact (hb y hy').1
  refine ⟨hf,?_⟩
  simp_rw [← Real.norm_eq_abs]
  rw [integral_prod _ hf.norm]
  apply ((Real.le_norm_self _).trans (norm_integral_le_of_norm_le hi he)).trans
  rw [integral_const_mul,integral_Ioi_rpow_of_lt h h0,
    show -(25:ℝ)/24+1 = -(1/24) by norm_num]
  have hu : Y^(-(1:ℝ)/24) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hy (by norm_num)
  rw [neg_div] at hu
  linarith [mul_le_mul_of_nonneg_left hu hM.le]
end P21481
