import P21481.PlaneHeightEndpoint
import P21481.PlaneHeightEstimate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open MeasureTheory Set
namespace P21481

theorem plane_arsinh_integral (q : ℝ) {Y : ℝ} (hy : 0 < Y) :
    IntegrableOn (fun t : ℝ => Real.arsinh (q/t)) (Ioc 0 Y) ∧
    (∫ t in Ioc 0 Y, Real.arsinh (q/t)) = planeHeightPrimitive q Y := by
  have hc : ContinuousOn (planeHeightPrimitive q) (Icc 0 Y) :=
    fun t ht => (plane_height_continuous q t ht.1).continuousWithinAt
  have hd : ∀ t ∈ Ioo 0 Y, HasDerivAt (planeHeightPrimitive q) (Real.arsinh (q/t)) t :=
    fun t ht => plane_height_deriv q ht.1
  have hi : IntegrableOn (fun t : ℝ => Real.arsinh (q/t)) (Ioc 0 Y) := by
    rcases le_total 0 q with h|h
    · exact intervalIntegral.integrableOn_deriv_of_nonneg hc hd fun t ht =>
        Real.arsinh_nonneg_iff.mpr (div_nonneg h ht.1.le)
    have hn : IntegrableOn (fun t : ℝ => -Real.arsinh (q/t)) (Ioc 0 Y) :=
      intervalIntegral.integrableOn_deriv_of_nonneg hc.neg (fun t ht => (hd t ht).neg)
        fun t ht => neg_nonneg.mpr (Real.arsinh_nonpos_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg h ht.1.le))
    simpa using hn.neg
  refine ⟨hi,?_⟩
  rw [← intervalIntegral.integral_of_le hy.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.le hc hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).mpr hi)]
  simp [planeHeightPrimitive]

theorem plane_height_log_bound {q Y : ℝ} (hy : 0 < Y) (hq : |q| ≤ Y) :
    |(∫ t in Ioc 0 Y, Real.arsinh (q/t)) - q * Real.log (Y/|q|)| ≤
      (1 + Real.log 3) * |q| := by
  rw [(plane_arsinh_integral q hy).2]
  exact plane_height_estimate hy hq
end P21481
