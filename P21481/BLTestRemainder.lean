import P21481.C2HessianForm
import P21481.BLCostBound
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open scoped NNReal
variable {F g : E → ℝ} {x : E} {R m : ℝ}

theorem bl_test_remainder (hg : DifferentiableAt ℝ g x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 (0:E), |g (x+v) - g (x-v) - 2*⟪gradient g x,v⟫| ≤ 2*ε*‖v‖ := by
  have h := hg.hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff] at h
  have hn : Tendsto (fun v : E => -v) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:E)
  filter_upwards [h hε,hn.eventually (h hε)] with v h1 h2
  simp only [Real.norm_eq_abs,norm_neg,map_neg,← sub_eq_add_neg] at h1 h2
  rw [inner_gradient_left,abs_le]
  constructor <;> linarith [(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,(abs_le.mp h2).2]
end P21481
