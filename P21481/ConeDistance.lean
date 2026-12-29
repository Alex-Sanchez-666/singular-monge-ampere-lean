import P21481.CollapseAxis
import Mathlib.Topology.MetricSpace.HausdorffDistance
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {N X : Set E} {x y m n p : E} {r : ℝ}

theorem CollapseAxis.dist_scale (h : CollapseAxis N p n) (hr : 0 < r) (x : E) :
    infDist (r • x) N = r * infDist x N := by
  have hn : N.Nonempty := ⟨0,h.zero⟩
  apply le_antisymm
  · rw [← div_le_iff₀' hr,le_infDist hn]
    intro y hy
    rw [div_le_iff₀' hr]
    have hh := infDist_le_dist_of_mem (x:=r • x) (h.scale hr.le hy)
    rwa [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hr.le,← dist_eq_norm] at hh
  rw [le_infDist hn]
  intro y hy
  have hh := mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem (x:=x)
    (h.scale (inv_nonneg.mpr hr.le) hy)) hr.le
  rwa [dist_eq_norm,← show ∀ v : E, ‖r • v‖ = r * ‖v‖ from fun v => by rw [norm_smul,Real.norm_of_nonneg hr.le],smul_sub,
    smul_inv_smul₀ hr.ne',← dist_eq_norm] at hh

theorem CollapseAxis.dist_shift (h : CollapseAxis N p n) (hr : 0 ≤ r) (x : E) :
    infDist (x + r • n) N ≤ infDist x N := by
  rw [le_infDist (show N.Nonempty from ⟨0,h.zero⟩)]
  intro y hy
  have hh := infDist_le_dist_of_mem (x:=x+r • n) (h.add hy (h.scale hr h.axis))
  rwa [dist_add_right] at hh

theorem CollapseAxis.pole_pos (h : CollapseAxis N p n) : 0 < ⟪p,n⟫ :=
  h.pos h.axis (norm_ne_zero_iff.mp (by rw [h.unit]; exact one_ne_zero))

theorem CollapseAxis.dist_pos (h : CollapseAxis N p n) (hx : x ∉ N) :
    0 < infDist x N := (h.closed.notMem_iff_infDist_pos ⟨0,h.zero⟩).mp hx
end P21481
