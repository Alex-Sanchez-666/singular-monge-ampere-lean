import P21481.BLLocalRemainder
import P21481.BLTestRemainder
import P21481.BLCompleteSquare
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open scoped NNReal
variable {F g : E → ℝ} {x : E} {R m : ℝ}

/-- The error estimate is uniform over the displacements of size O(t),
including a maximizer that may change discontinuously with t. -/
theorem bl_uniform_gap (hf : ContDiff ℝ 2 F) (hg : DifferentiableAt ℝ g x)
    {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ v : E, ‖v‖ ≤ t*B →
      |blGap F g t x v - (2*t*⟪gradient g x,v⟫ - lineSecond F x v)| ≤ ε * t^2 := by
  let a := ε / (2*B+B^2)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp
    ((bl_local_remainder hf x ha).and (bl_test_remainder hg ha))
  have ht : Tendsto (fun t : ℝ => t*B) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const B
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hδ)] with t hp ht' v hv
  have hpos : 0 < t := hp
  obtain ⟨h1,h2⟩ := h (show dist v 0 < δ by rw [dist_zero_right]; exact hv.trans_lt ht')
  have h3 := h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) hv 2) ha.le)
  have h4 := mul_le_mul_of_nonneg_left (h2.trans
    (mul_le_mul_of_nonneg_left hv (by positivity))) hpos.le
  have h4' : |t * (g (x+v) - g (x-v) - 2*⟪gradient g x,v⟫)| ≤ t*(2*a*(t*B)) := by
    rw [abs_mul,abs_of_pos hpos]
    exact h4
  have he : ε * t^2 = a*(t*B)^2 + t*(2*a*(t*B)) := by
    unfold a
    field_simp
    ring
  rw [he,abs_le]
  unfold blGap
  constructor <;> linarith [(abs_le.mp h3).1,(abs_le.mp h3).2,(abs_le.mp h4').1,(abs_le.mp h4').2]
end P21481
