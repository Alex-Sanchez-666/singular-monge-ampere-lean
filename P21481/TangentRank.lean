import P21481.SphereCollapse
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {N X : Set E} {x y m n p : E} {r : ℝ}

noncomputable def tangentRank (N : Set E) (p n x : E) : E :=
  ‖x‖ • (coneDirection N p n x - n)

theorem CollapseAxis.rank_zero (h : CollapseAxis N p n) (x : E) :
    tangentRank N p n x = 0 ↔ x ∈ N := by
  by_cases hx : x = 0
  · simp [hx,tangentRank,h.zero]
  rw [tangentRank,smul_eq_zero,or_iff_right (norm_ne_zero_iff.mpr hx),
    sub_eq_zero,h.direction_fiber hx]

theorem CollapseAxis.rank_continuous (h : CollapseAxis N p n) :
    Continuous (tangentRank N p n) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε/2,by positivity,?_⟩
    intro x hx
    rw [(h.rank_zero _).mpr h.zero,dist_zero_right]
    rw [dist_zero_right] at hx
    by_cases hx' : x = 0
    · simpa [hx',tangentRank] using hε
    have hn : ‖coneDirection N p n x‖ = 1 := polarUnit_norm (h.lift_ne hx')
    have hh := norm_sub_le (coneDirection N p n x) n
    rw [h.unit,hn] at hh
    rw [tangentRank,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hh (norm_nonneg x)).trans_lt (by linarith)
  exact continuousAt_id.norm.smul ((h.direction_continuous hz).sub continuousAt_const)

theorem CollapseAxis.rank_sphere (h : CollapseAxis N p n) (hr : 0 < r) :
    tangentRank N p n '' sphere (0:E) r = sphere (-(r • n)) r := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    have he := mem_sphere_zero_iff_norm.mp hx
    have hn : ‖coneDirection N p n x‖ = 1 :=
      polarUnit_norm (h.lift_ne (norm_ne_zero_iff.mp (he.trans_ne hr.ne')))
    rw [mem_sphere,dist_eq_norm,tangentRank,he,smul_sub,sub_neg_eq_add,
      sub_add_cancel,norm_smul,Real.norm_of_nonneg hr.le,hn,mul_one]
  intro hz
  rw [mem_sphere,dist_eq_norm,sub_neg_eq_add] at hz
  have hn : ‖r⁻¹ • (z+r • n)‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),hz,inv_mul_cancel₀ hr.ne']
  obtain ⟨x,hx,he⟩ := h.direction_onto hn hr
  exact ⟨x,mem_sphere_zero_iff_norm.mpr hx,by
    rw [tangentRank,hx,he,smul_sub,smul_inv_smul₀ hr.ne',add_sub_cancel_right]⟩
end P21481
