import P21481.SchauderRadiusIdentity
import P21481.SmoothPlus
open scoped ContDiff
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem schRadius_arithmetic {r c Z W T N M V : ℝ} (d : ℕ)
    (hr : 0 < r) (hc : 0 < c) (hw : 0 < W) (hz : W ≤ Z)
    (ht : 0 ≤ T) (hn : 0 ≤ N) (hm : 0 ≤ M) (hv : 0 ≤ V) :
    |-r / (2*c*(r^d*Z))| * (r^d * (N * Real.sqrt r * M * ((r⁻¹)^2 * T) * V)) ≤
    ((T*V*N/(c*W))*M/2) / Real.sqrt r := by
  have hp := hw.trans_le hz
  have hs := Real.sqrt_pos.mpr hr
  rw [abs_div,abs_neg,abs_of_pos hr,abs_of_pos (by positivity : 0 < 2*c*(r^d*Z))]
  calc
    _ = ((T*V*N/(c*Z))*M/2) / Real.sqrt r := by
      field_simp
      rw [Real.sq_sqrt hr.le]
      ring
    _ ≤ _ := by gcongr

end P21481
