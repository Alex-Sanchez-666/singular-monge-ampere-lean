import P21481.LevelTest
import P21481.Coordinates
open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem slopeImage_small_ball {D : Set E} {u : E → ℝ} {M : ℝ}
    (hn : ∀ z ∈ D, 0 ≤ u z) (hD : ball (0:E) 1 ⊆ D) (hM : 0 < M)
    (hbound : sectionAt D u 1 ⊆ closedBall (0:E) M) :
    slopeImage D u (ball (0:E) (1 / (M+1))) ⊆ closedBall (0:E) M := by
  have hden : 0 < M+1 := by linarith
  have hr : 1 / (M+1) ≤ 1 := (div_le_one hden).mpr (by linarith)
  rintro y ⟨x,hx,hy⟩
  have hxD : x ∈ D := hD (ball_subset_ball hr hx)
  have hxnorm : ‖x‖ < 1 / (M+1) := by simpa using hx
  have hxprod := (lt_div_iff₀ hden).mp hxnorm
  apply hbound
  apply section_level_test hn one_pos hxD _ hy
  intro p hp
  have hpnorm : ‖p‖ ≤ M := by simpa using hbound hp
  have hi := (real_inner_le_norm p x).trans
    (mul_le_mul_of_nonneg_right hpnorm (norm_nonneg x))
  nlinarith [norm_nonneg x]

/-- Maximizing the dual pairing in the inner half-ball gives a bounded
inverse rank. This replaces the variation estimate in the mass argument. -/
theorem normal_mass_slope_ball {D : Set E} {u : E → ℝ} {c : E}
    (hD : IsCompact D) (hu : ContinuousOn u D)
    (h0 : (0:E) ∈ D) (hu0 : u 0 = 0)
    (hsec : closedBall c 1 ⊆ sectionAt D u 1) :
    ball c (1/2) ⊆ slopeImage D u (ball 0 3) := by
  intro y hy
  have hy' : ‖y-c‖ < 1/2 := by simpa only [mem_ball, dist_eq_norm] using hy
  obtain ⟨x,hx,hmin⟩ := hD.exists_isMinOn ⟨0,h0⟩
    (hu.sub (continuous_const.inner continuous_id).continuousOn :
      ContinuousOn (fun z => u z - ⟪y,z⟫) D)
  have hmin0 : u x - ⟪y,x⟫ ≤ 0 := by
    have h : u x - ⟪y,x⟫ ≤ u 0 - ⟪y,(0:E)⟫ := hmin h0
    simpa only [hu0,inner_zero_right,sub_zero] using h
  have hx2 : ‖x‖ ≤ 2 := by
    by_cases hx0 : x = 0
    · simp [hx0]
    have hnx := norm_pos_iff.mpr hx0
    let q := y + (1 / (2*‖x‖)) • x
    have hrad : ‖(1 / (2*‖x‖)) • x‖ = 1/2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
    have hq : q ∈ closedBall c 1 := by
      rw [mem_closedBall, dist_eq_norm]
      have he : q-c = (y-c) + (1 / (2*‖x‖)) • x := by unfold q; abel
      rw [he]
      exact (norm_add_le _ _).trans (by rw [hrad]; linarith)
    have hs := hsec hq x hx
    have hi : ⟪q,x⟫ = ⟪y,x⟫ + ‖x‖/2 := by
      unfold q
      rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
      field_simp
    rw [hi] at hs
    linarith
  refine ⟨x, ?_, ?_⟩
  · simpa only [mem_ball, dist_zero_right] using hx2.trans_lt (show (2:ℝ) < 3 by norm_num)
  · intro z hz
    have h : u x - ⟪y,x⟫ ≤ u z - ⟪y,z⟫ := hmin hz
    rw [inner_sub_right]
    linarith
end P21481
