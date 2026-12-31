import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481

theorem regularized_energy_le {r η s z R e : ℝ} (hr : 0 < r) (hη : 0 < η)
    (hs : 0 ≤ s) (he : 0 ≤ e) (hz : 0 ≤ z) (hzR : z ≤ R) :
    (r / (r+η))^2 * s + e * z^2 ≤ s + R^2 * e := by
  have ha : r / (r+η) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have ht := pow_le_pow_left₀ (by positivity) ha 2
  rw [one_pow] at ht
  rw [mul_comm (R^2)]
  exact add_le_add (mul_le_of_le_one_left hs ht)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hzR 2) he)

end P21481
