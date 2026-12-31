import P21481.SpinGapLimit
import P21481.SphereTrace
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {k : ℕ} (b : OrthonormalBasis (Fin k) ℝ E)


theorem sphereTrace_eq (K : NonemptyCompacts E) {x p : E} {H : E →L[ℝ] E}
    (ha : SecondExpansion (fun z => bodyGain K z 0) x p H)
    (hp : ⟪x,p⟫ = bodyGain K x 0) (hx : ‖x‖ = 1) (hz : H x = 0) :
    sphereTrace b K x = ENNReal.ofReal (LinearMap.trace ℝ E H.toLinearMap) := by
  have ht : Tendsto (fun n : ℕ => (1:ℝ) / (n+1:ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun n => mem_Ioi.mpr (by positivity)
  have he := spinGap_limit b ha ((real_inner_comm _ _).trans hp) hx hz
  exact (ENNReal.tendsto_ofReal (he.comp ht)).liminf_eq

end P21481
