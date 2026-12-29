import P21481.GaugeStrict
import P21481.UniformHessian
import Mathlib.Analysis.LocallyConvex.Bounded
open Set Filter Topology
open scoped ContDiff
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Set E} {x y v : E}
variable [FiniteDimensional ℝ E]

theorem gaugeSq_bounds (hc : Convex ℝ W) (h0 : W ∈ 𝓝 0)
    (hb : Bornology.IsBounded W) (hW : CurvedSection W) :
    (∀ z, z ≠ 0 → ContDiffAt ℝ ∞ (gaugeSq W) z) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ z, z ≠ 0 → ∀ v,
      c*‖v‖^2 ≤ lineSecond (gaugeSq W) z v ∧ lineSecond (gaugeSq W) z v ≤ C*‖v‖^2 := by
  have hpos (z : E) (hz : z ≠ 0) : 0 < gauge W z :=
    (gauge_pos (absorbent_nhds_zero h0) (NormedSpace.isVonNBounded_of_isBounded ℝ hb)).mpr hz
  have hs : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ (gaugeSq W) z :=
    fun z hz => (smooth_gauge_at hc h0 hW (hpos z hz)).pow 2
  exact ⟨hs,uniform_hessian_bounds hs (gaugeSq_scale W)
    (fun z hz _ hv => gaugeSq_hessian_pos hc h0 hW (hpos z hz) hv)⟩
end P21481
