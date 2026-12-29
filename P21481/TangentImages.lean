import P21481.TangentRank
import P21481.TangentRadius
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {N X : Set E} {x y m n p : E} {r : ℝ}

theorem CollapseAxis.rank_radius (h : CollapseAxis N p n) (hx : x ∉ N) :
    0 < -2*⟪tangentRank N p n x,n⟫ ∧ tangentRadius n (tangentRank N p n x) = ‖x‖ := by
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr fun he => hx (he.symm ▸ h.zero)
  apply tangent_radius h.unit (mt (h.rank_zero x).mp hx) hp
  rw [← h.rank_sphere hp]
  exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr rfl)

theorem CollapseAxis.rank_injective (h : CollapseAxis N p n) : InjOn (tangentRank N p n) Nᶜ := by
  intro x hx y hy he
  have hh := (h.rank_radius hx).2
  rw [he,(h.rank_radius hy).2] at hh
  apply h.direction_equal hx hy hh.symm
  rw [tangentRank,tangentRank,← hh] at he
  have hn : y ≠ 0 := fun h' => hy (h'.symm ▸ h.zero)
  exact sub_left_inj.mp (smul_right_injective E (norm_ne_zero_iff.mpr hn) he)

theorem CollapseAxis.rank_preimage (h : CollapseAxis N p n) (hy : y ≠ 0)
    (hp : 0 < -2*⟪y,n⟫) :
    ∃ x, tangentRank N p n x = y ∧ ‖x‖ = tangentRadius n y := by
  let t := tangentRadius n y
  have ht : 0 < t := div_pos (by positivity) hp
  have hs : y ∈ sphere (-(t • n)) t := by
    rw [mem_sphere]
    have he : t*(-2*⟪y,n⟫) = ‖y‖^2 := div_mul_cancel₀ _ hp.ne'
    have hh := tangent_square h.unit y t
    exact (sq_eq_sq₀ dist_nonneg ht.le).mp (by linarith)
  rw [← h.rank_sphere ht] at hs
  obtain ⟨x,hx,he⟩ := hs
  exact ⟨x,he,mem_sphere_zero_iff_norm.mp hx⟩

theorem CollapseAxis.rank_closedBall (h : CollapseAxis N p n) (hr : 0 < r) :
    tangentRank N p n '' closedBall (0:E) r = closedBall (-(r • n)) r := by
  ext y
  by_cases hy : y = 0
  · subst y
    have h0 : (0:E) ∈ closedBall (-(r • n)) r := by
      rw [mem_closedBall,dist_zero_left,norm_neg,norm_smul,Real.norm_of_nonneg hr.le,h.unit,mul_one]
    exact iff_of_true ⟨0,mem_closedBall_self hr.le,(h.rank_zero 0).mpr h.zero⟩ h0
  rw [tangent_closed_iff h.unit hy hr]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨hp,he⟩ := h.rank_radius (mt (h.rank_zero x).mpr hy)
    exact ⟨hp,he.trans_le (mem_closedBall_zero_iff.mp hx)⟩
  rintro ⟨hp,hle⟩
  obtain ⟨x,he,hh⟩ := h.rank_preimage hy hp
  exact ⟨x,mem_closedBall_zero_iff.mpr (hh.trans_le hle),he⟩

theorem CollapseAxis.rank_ball (h : CollapseAxis N p n) :
    tangentRank N p n '' ball (0:E) 1 = insert 0 (ball (-n) 1) := by
  ext y
  by_cases hy : y = 0
  · subst y
    exact iff_of_true ⟨0,mem_ball_self one_pos,(h.rank_zero 0).mpr h.zero⟩ (mem_insert _ _)
  rw [mem_insert_iff,or_iff_right hy,tangent_open_iff h.unit]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨hp,he⟩ := h.rank_radius (mt (h.rank_zero x).mpr hy)
    exact ⟨hp,he.trans_lt (mem_ball_zero_iff.mp hx)⟩
  rintro ⟨hp,hle⟩
  obtain ⟨x,he,hh⟩ := h.rank_preimage hy hp
  exact ⟨x,mem_ball_zero_iff.mpr (hh.trans_lt hle),he⟩
end P21481
