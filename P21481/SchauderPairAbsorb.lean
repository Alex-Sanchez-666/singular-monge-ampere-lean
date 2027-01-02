import P21481.SchauderPairConstants
open Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {H : E → F} {x y : E} {B J M : ℝ}

/-- A comparison of averages at two nearby centers gives the half-Hölder
estimate. Maximize a continuous difference, avoiding any hypothesis that
the Hölder seminorm of H is finite. -/
theorem schauder_pair_absorb [ProperSpace E] (hB : 0 < B) (hM : 0 ≤ M)
    (hc : ContinuousOn H (closedBall 0 (3/4)))
    (hb : ∀ p ∈ closedBall (0:E) (3/4), ‖H p‖ ≤ M)
    (he : ∀ p ∈ ball (0:E) (1/2), ∀ z : E, ∀ r : ℝ, 0 < r → r ≤ 1/8 →
      ‖z-p‖ ≤ r/2 → ∀ D ≥ (0:ℝ), (∀ w ∈ closedBall p (2*r), ‖H w - H p‖ ≤ D) →
        ‖H z - H p‖ ≤ B * Real.sqrt r * M + B * (‖z-p‖/r + Real.sqrt r) * D)
    {q t C : ℝ} (hq : 2 ≤ q) (ht : 0 < t) (ht' : t ≤ 1/4) (hC : 0 < C)
    (h1 : 2*B*q ≤ C) (h2 : 2*q ≤ C*t) (h3 : B * (1/q^2+t) * (2*q) ≤ 1/2)
    (hx : x ∈ ball (0:E) (1/2)) (hy : y ∈ ball (0:E) (1/2)) :
    ‖H y - H x‖ ≤ C * M * Real.sqrt ‖y-x‖ := by
  have hp : 0 < q := by linarith
  have hu : ball (0:E) (1/2) ⊆ closedBall 0 (3/4) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
  have haux (z : E) (hz : z ∈ closedBall (0:E) (3/4))
      (h : C*M*Real.sqrt ‖z-x‖ < ‖H z-H x‖) :
      ∃ r : ℝ, 0 < r ∧ r ≤ 1/8 ∧ ‖z-x‖ ≤ r/2 ∧ Real.sqrt r = q * Real.sqrt ‖z-x‖ ∧
        ‖z-x‖/r = 1/q^2 ∧ Real.sqrt r ≤ t := by
    have hn := (norm_sub_le (H z) (H x)).trans (add_le_add (hb z hz) (hb x (hu hx)))
    have hd : z ≠ x := by rintro rfl; simp at h
    apply schauder_pair_scale_choice hq ht ht' h2 (norm_pos_iff.mpr (sub_ne_zero.mpr hd))
    by_contra! h'
    linarith [mul_le_mul_of_nonneg_right h' hM]
  by_contra! hbad
  obtain ⟨r₀,_,hr₀,hd₀,_⟩ := haux y (hu hy) hbad
  have hy' : y ∈ closedBall x (1/4) := by rw [mem_closedBall,dist_eq_norm]; linarith
  have hs : closedBall x (1/4) ⊆ closedBall (0:E) (3/4) := by
    intro z hz
    rw [mem_closedBall]
    linarith [dist_triangle z x 0,mem_ball.mp hx,mem_closedBall.mp hz]
  let G := fun z => ‖H z-H x‖ - C*M*Real.sqrt ‖z-x‖
  have hg : ContinuousOn G (closedBall x (1/4)) :=
    ((hc.mono hs).sub continuousOn_const).norm.sub
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).norm.sqrt))
  obtain ⟨z,hz,hmax⟩ := (isCompact_closedBall x (1/4)).exists_isMaxOn ⟨y,hy'⟩ hg
  have hg' : C*M*Real.sqrt ‖z-x‖ < ‖H z-H x‖ :=
    sub_pos.mp (lt_of_lt_of_le (sub_pos.mpr hbad) (hmax hy'))
  obtain ⟨r,hr,hr',hd,hq',hd',ht''⟩ := haux z (hs hz) hg'
  have hD (w : E) (hw : w ∈ closedBall x (2*r)) :
      ‖H w-H x‖ ≤ (2*q)*‖H z-H x‖ := by
    have hh : G w ≤ G z := hmax (closedBall_subset_closedBall (by linarith : 2*r ≤ 1/4) hw)
    have hl : Real.sqrt ‖w-x‖ ≤ 2 * Real.sqrt r := by
      apply Real.sqrt_le_iff.mpr
      rw [mul_pow,Real.sq_sqrt hr.le]
      rw [mem_closedBall,dist_eq_norm] at hw
      exact ⟨by positivity,by linarith⟩
    rw [hq'] at hl
    unfold G at hh
    linarith [mul_le_mul_of_nonneg_left hl (mul_nonneg hC.le hM),
      mul_le_mul_of_nonneg_left hg'.le (show 0 ≤ 2*q-1 by linarith)]
  have h := he x hx z r hr hr' hd _ (by positivity) hD
  rw [hd'] at h
  have hk : B * (1/q^2+Real.sqrt r) * (2*q) ≤ 1/2 :=
    le_trans (by gcongr) h3
  rw [hq'] at h hk
  linarith [mul_le_mul_of_nonneg_right hk (norm_nonneg (H z-H x)),
    mul_le_mul_of_nonneg_right h1 (mul_nonneg hM (Real.sqrt_nonneg ‖z-x‖))]
end P21481
