import P21481.CompactPatches
import P21481.ExtremePoint
import P21481.SectionWidth
import Mathlib.Analysis.Convex.KreinMilman

open Set Metric MeasureTheory
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Placing all nonzero extreme points on a common centered sphere
forces the polar cone to contain a closed ball of positive radius. -/
theorem polar_interior_of_extreme_sphere {Z : Set E} (hk : IsCompact Z) (hc : Convex ℝ Z)
    (h0 : (0:E) ∈ Z.extremePoints ℝ) {R : ℝ} (hr : 0 < R)
    (hs : ∀ z ∈ Z.extremePoints ℝ, z ≠ 0 → z ∈ sphere 0 R) :
    ∃ v : E, ∃ r > 0, ∀ y ∈ closedBall v r, ∀ z ∈ Z, ⟪y,z⟫ ≤ 0 := by
  obtain ⟨B,hb,hbc,hba,hbf⟩ := compact_away_extreme hk hc h0 hr
  obtain ⟨f,b,hf,hb0⟩ := geometric_hahn_banach_closed_point hbc hb.isClosed hba
  rw [map_zero] at hb0
  let v := (InnerProductSpace.toDual ℝ E).symm f
  have hp : 0 < -b / R := div_pos (neg_pos.mpr hb0) hr
  refine ⟨v,-b/R,hp,?_⟩
  intro y hy
  have hs' : Z.extremePoints ℝ ⊆ {z | ⟪y,z⟫ ≤ 0} := by
    intro z hz
    by_cases he : z = 0
    · simp [he]
    have hzs := hs z hz he
    have hn : ‖z‖ = R := by simpa using hzs
    have hv : ⟪v,z⟫ < b := by
      unfold v
      rw [InnerProductSpace.toDual_symm_apply]
      exact hf z (hbf ⟨hz.1,hzs⟩)
    rw [mem_closedBall,dist_eq_norm] at hy
    have hh := real_inner_le_norm (y-v) z
    rw [inner_sub_left,hn] at hh
    change ⟪y,z⟫ ≤ 0
    linarith [(le_div_iff₀ hr).mp hy]
  have hh : Z ⊆ {z | ⟪y,z⟫ ≤ 0} := by
    rw [← closure_convexHull_extremePoints hk hc]
    exact closure_minimal (convexHull_min hs' (convex_halfSpace_le (innerSL ℝ y).isLinear 0))
      (isClosed_le (continuous_const.inner continuous_id) continuous_const)
  exact fun _ hz => hh hz
end P21481
