import P21481.Sections

open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {D : Set E} {u : E → ℝ} {x : E} {t : ℝ}

/-- The support-function test for slopes, before the change of coordinates.
A slope above the requested height could be contracted to that height. -/
theorem section_level_test (hn : ∀ z ∈ D, 0 ≤ u z) (ht : 0 < t)
    (hx : x ∈ D) (h : ∀ y ∈ sectionAt D u t, ⟪y,x⟫ < t) :
    slopes D u x ⊆ sectionAt D u t := by
  intro p hp
  by_cases he : ⟪p,x⟫ ≤ t
  · intro z hz
    have hs := hp z hz
    rw [inner_sub_right] at hs
    linarith [hn x hx]
  have hl := lt_of_not_ge he
  have hpos := ht.trans hl
  let a := t / ⟪p,x⟫
  have ha : 0 < a := div_pos ht hpos
  have ha1 : a ≤ 1 := (div_le_one hpos).mpr hl.le
  have heq : a * ⟪p,x⟫ = t := div_mul_cancel₀ _ hpos.ne'
  have hm : a • p ∈ sectionAt D u t := by
    intro z hz
    rw [real_inner_smul_left]
    have hs := hp z hz
    rw [inner_sub_right] at hs
    have hh : ⟪p,z⟫ ≤ u z + ⟪p,x⟫ := by linarith [hn x hx]
    nlinarith [mul_le_mul_of_nonneg_left hh ha.le,
      mul_le_mul_of_nonneg_right ha1 (hn z hz)]
  have hc := h _ hm
  rw [real_inner_smul_left, heq] at hc
  exact (lt_irrefl _ hc).elim

/-- The same test puts the rank strictly inside the unit ball. -/
theorem unit_level_test (hn : ∀ z ∈ closedBall (0:E) 1, 0 ≤ u z) (ht : 0 < t)
    (h : ∀ y ∈ sectionAt (closedBall (0:E) 1) u t, ⟪y,x⟫ < t) :
    x ∈ ball (0:E) 1 ∧
      slopes (closedBall 0 1) u x ⊆ sectionAt (closedBall 0 1) u t := by
  have hx : x ∈ ball (0:E) 1 := by
    rw [mem_ball, dist_zero_right]
    by_contra! hn1
    have hp := zero_lt_one.trans_le hn1
    have hm : (t / ‖x‖) • x ∈ closedBall (0:E) t := by
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (div_pos ht hp).le,
        div_mul_cancel₀ _ hp.ne']
    have hh := h _ (closedBall_subset_sectionAt Subset.rfl hn ht.le hm)
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,← mul_assoc,
      div_mul_cancel₀ _ hp.ne'] at hh
    exact hh.not_ge (le_mul_of_one_le_right ht.le hn1)
  exact ⟨hx, section_level_test hn ht (ball_subset_closedBall hx) h⟩
end P21481
