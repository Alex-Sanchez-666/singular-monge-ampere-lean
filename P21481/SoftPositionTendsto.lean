import P21481.SoftErrorIntegral
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


theorem soft_position_tendsto {η : ℕ → ℝ} (ht : Tendsto η atTop (𝓝[>] 0))
    {m : ℕ → E} {p : E} (hm : Tendsto m atTop (𝓝 p))
    (x : E) {r : ℝ} (hr : 0 < r) (b : ℝ) :
    Tendsto (fun n => ENNReal.ofReal (Real.exp (-(r^b))) *
      ENNReal.ofReal (‖(r + η n)⁻¹ • x - m n‖^2)) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-(r^b))) * ENNReal.ofReal (‖r⁻¹ • x - p‖^2))) := by
  have hu : Tendsto (fun n => r + η n) atTop (𝓝 r) := by
    simpa using (tendsto_const_nhds (x := r)).add (ht.mono_right nhdsWithin_le_nhds)
  have hs := ((hu.inv₀ hr.ne').smul (tendsto_const_nhds (x := x))).sub hm
  exact ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (hs.norm.pow 2))
    (Or.inr ENNReal.ofReal_ne_top)

end P21481
