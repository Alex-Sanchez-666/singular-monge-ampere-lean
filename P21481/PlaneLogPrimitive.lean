import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open MeasureTheory Set Filter Topology
namespace P21481
noncomputable section

def planeLogPrimitive (A : ℝ → ℝ) (t : ℝ) :=
  ∫ s in (1:ℝ)..Real.exp t, A (max 1 s)/max 1 s

theorem plane_log_primitive {A : ℝ → ℝ} (h : Continuous (fun P : ℝ => A (max 1 P)))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (planeLogPrimitive A) (A (Real.exp t)) t ∧
    planeLogPrimitive A t = ∫ s in Ioc 1 (Real.exp t), A s/s := by
  have he := Real.one_le_exp_iff.mpr ht
  have hc : Continuous (fun s : ℝ => A (max 1 s)/max 1 s) :=
    h.div (continuous_const.max continuous_id') fun _ => (zero_lt_one.trans_le (le_max_left _ _)).ne'
  constructor
  · have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 1 (Real.exp t))
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    apply (hd.comp t (Real.hasDerivAt_exp t)).congr_deriv
    rw [max_eq_right he,div_mul_cancel₀ _ (Real.exp_pos t).ne']
  unfold planeLogPrimitive
  rw [intervalIntegral.integral_of_le he]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  simp only [max_eq_right hs.1.le]
end
end P21481
