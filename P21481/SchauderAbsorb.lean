import P21481.SchauderPeak
open Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {H : E → F} {x y : E} {B J M : ℝ}

theorem schauder_small_radius (hB : 0 < B) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ B * Real.sqrt δ ≤ 1/8 := by
  let δ := min (1/2) ((1/8/B)^2)
  refine ⟨δ,by unfold δ; positivity,min_le_left _ _,?_⟩
  rw [mul_comm,← le_div_iff₀ hB]
  exact (Real.sqrt_le_iff.mpr ⟨by positivity,min_le_right _ _⟩)

theorem schauder_absorb_peak [ProperSpace E] (hB : 0 < B)
    (hc : ContinuousOn H (closedBall 0 (7/8)))
    (he : ∀ x ∈ ball (0:E) (7/8), ∀ r : ℝ, 0 < r → r ≤ (7/8 - ‖x‖)/2 →
      ∀ M ≥ (0:ℝ), (∀ z ∈ closedBall x r, ‖H z‖ ≤ M) →
        r^2 * ‖H x‖ ≤ B * J + B * Real.sqrt r * r^2 * M)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/2) (hsmall : B * Real.sqrt δ ≤ 1/8)
    (hJ : 0 ≤ J) :
    ∀ y ∈ closedBall (0:E) (3/4), ‖H y‖ ≤ (128*B/δ^2)*J := by
  obtain ⟨x,hx,hy,hz⟩ := schauder_weighted_peak hc
  intro y h
  have hx' := mem_closedBall_zero_iff.mp hx
  rcases hx'.eq_or_lt with heq|hlt
  · apply (hy y h).trans
    rw [heq,sub_self]
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul]
    positivity
  let d := 7/8 - ‖x‖
  have hp : 0 < d := sub_pos.mpr hlt
  have hu : d ≤ 1 := by unfold d; linarith [norm_nonneg x]
  let r := δ*d
  have hr : 0 < r := mul_pos hd hp
  have hb : r ≤ d/2 := by unfold r; nlinarith
  have ha := he x (mem_ball_zero_iff.mpr hlt) r hr hb (4*‖H x‖)
    (by positivity) (fun z h => hz z (closedBall_subset_closedBall hb h))
  have hs : B * Real.sqrt r ≤ 1/8 :=
    le_trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_of_le_one_right hd.le hu)) hB.le) hsmall
  have hm : r^2 * ‖H x‖ ≤ 2 * B * J := by
    linarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ r^2 * ‖H x‖ by positivity)]
  apply (hy y h).trans
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hd)]
  unfold r d at hm
  linarith
end P21481
