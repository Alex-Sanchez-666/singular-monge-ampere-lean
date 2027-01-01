import P21481.ShortSliceVolume
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem convex_ball_mix {S : Set E} (hc : Convex ℝ S) {x y : E} {r a b : ℝ}
    (hx : closedBall x r ⊆ S) (hy : y ∈ S) (ha : 0 < a) (hb : 0 ≤ b) (hab : a+b=1) :
    closedBall (a • x + b • y) (a*r) ⊆ S := by
  intro z hz
  let w := z - (a • x + b • y)
  have hw : ‖w‖ ≤ a*r := by simpa only [mem_closedBall,dist_eq_norm,w] using hz
  have hu : x + a⁻¹ • w ∈ closedBall x r := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr ha).le,inv_mul_le_iff₀ ha]
    exact hw
  have h := hc (hx hu) hy ha.le hb hab
  rw [smul_add,smul_inv_smul₀ ha.ne',add_right_comm,add_comm _ w] at h
  rwa [show w + (a • x + b • y) = z from sub_add_cancel _ _] at h

end P21481
