import P21481.AxisShiftRange
import P21481.PolarUnit
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {N X : Set E} {x y m n p : E} {r : ℝ}

noncomputable def coneLift (N : Set E) (p n x : E) :=
  infDist x N • x + (max 0 ⟪p,x⟫)^2 • n

noncomputable def coneDirection (N : Set E) (p n x : E) :=
  polarUnit (coneLift N p n x)

theorem CollapseAxis.lift_out (h : CollapseAxis N p n) (hx : x ∉ N) :
    coneLift N p n x = infDist x N • axisShift N p n x := by
  rw [coneLift,axisShift,axisWeight,smul_add,smul_smul,mul_div_cancel₀ _ (h.dist_pos hx).ne']

theorem CollapseAxis.shift_ne (h : CollapseAxis N p n) (hx : x ∉ N) :
    axisShift N p n x ≠ 0 := by simpa using h.shift_avoids hx (le_refl 0)

theorem CollapseAxis.lift_ne (h : CollapseAxis N p n) (hx : x ≠ 0) :
    coneLift N p n x ≠ 0 := by
  by_cases hi : x ∈ N
  · have hp := h.pos hi hx
    rw [coneLift,infDist_zero_of_mem hi,zero_smul,zero_add,max_eq_right hp.le]
    exact smul_ne_zero (by positivity) (norm_ne_zero_iff.mp (by rw [h.unit]; norm_num))
  rw [h.lift_out hi]
  exact smul_ne_zero (h.dist_pos hi).ne' (h.shift_ne hi)

theorem CollapseAxis.direction_out (h : CollapseAxis N p n) (hx : x ∉ N) :
    coneDirection N p n x = polarUnit (axisShift N p n x) := by
  rw [coneDirection,h.lift_out hx,polarUnit_scale (h.dist_pos hx)]

theorem CollapseAxis.direction_fiber (h : CollapseAxis N p n) (hx : x ≠ 0) :
    coneDirection N p n x = n ↔ x ∈ N := by
  constructor
  · intro he
    by_contra hi
    rw [h.direction_out hi] at he
    exact h.shift_avoids hi (norm_nonneg (axisShift N p n x))
      ((polarUnit_recover _).symm.trans (congrArg (fun z => ‖axisShift N p n x‖ • z) he))
  intro hi
  have hp := h.pos hi hx
  rw [coneDirection,coneLift,infDist_zero_of_mem hi,zero_smul,zero_add,max_eq_right hp.le,
    polarUnit_scale (sq_pos_of_pos hp),polarUnit,h.unit,inv_one,one_smul]

theorem CollapseAxis.direction_continuous (h : CollapseAxis N p n) (hx : x ≠ 0) :
    ContinuousAt (coneDirection N p n) x := by
  have hc : Continuous (coneLift N p n) :=
    ((continuous_infDist_pt N).smul continuous_id).add
      (((continuous_const.max (continuous_const.inner continuous_id)).pow 2).smul continuous_const)
  exact (polarUnit_continuous (h.lift_ne hx)).comp hc.continuousAt
end P21481
