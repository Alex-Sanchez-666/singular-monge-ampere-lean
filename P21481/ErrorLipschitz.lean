import P21481.SlopeErrorAlongSegment
open MeasureTheory Metric Set Filter Topology
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem error_lipschitz (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ) (cmp : AlexandrovZeroComparison μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E) (hd : 1 < Module.finrank ℝ E) :
    let d := Module.finrank ℝ E
    let κ := 1+(d:ℝ)⁻¹
    let W := modelRadial (E := E) d (μ.real (ball (0:E) 1))
    ∃ e > (0:ℝ), ∃ L > (0:ℝ), ∀ A ∈ Ioc (0:ℝ) e, ∀ u : EntirePotential μ, u.Pinched A →
    (∀ z : E, |u.f z - W z| ≤ A * ‖z‖^κ) →
    ∀ x : E, x ≠ 0 → ∀ y ∈ ball x ‖x‖,
      |(u.f y - W y)/A - (u.f x - W x)/A| ≤ (2*‖x‖)^(κ-1) * ‖y-x‖ * L := by
  intro d κ W
  obtain ⟨e,he,L,hL,h⟩ := linear_slopes_of_value μ dir cmp reg sch hd (K := 1) one_pos
  refine ⟨e,he,L,hL,?_⟩
  intro A hA u hu hb x hx y hy
  have ha := hA.1
  have hs := h A ⟨ha.le,hA.2⟩ u hu (by
    intro z hz
    rw [one_mul]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _)).mpr (hb z))
  have hn (z : E) (hz : z ∈ ball x ‖x‖) : z ≠ 0 := by
    rintro rfl
    simp at hz
  have hw (z : E) (hz : z ∈ ball x ‖x‖) : DifferentiableAt ℝ W z :=
    (model_gradient (show 0 < d by unfold d; omega) _ (hn z hz)).differentiableAt
  have hp (z : E) (hz : z ∈ ball x ‖x‖) (p : E) (hpe : p ∈ slopes univ u.f z) :
      ‖p-gradient W z‖ ≤ L*A*(2*‖x‖)^(κ-1) := by
    have hm : ‖z‖ ≤ 2*‖x‖ := by
      have hz' := mem_ball.mp hz
      rw [dist_eq_norm] at hz'
      linarith [norm_sub_norm_le z x]
    have ht := (le_add_of_nonneg_left (div_nonneg (abs_nonneg _) (by positivity))).trans
      (hs z (hn z hz) p hpe)
    unfold κ
    rw [add_sub_cancel_left]
    exact ((div_le_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hn z hz)) _)).mp ht).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hm (by positivity)) (by positivity))
  have hx' := mem_ball_self (x := x) (norm_pos_iff.mpr hx)
  have h₁ := slope_error_along_segment u.convex (convex_ball x ‖x‖) hw hp hx' hy
  have h₂ := slope_error_along_segment u.convex (convex_ball x ‖x‖) hw hp hy hx'
  rw [norm_sub_rev x y] at h₂
  rw [← sub_div,abs_div,abs_of_pos ha,div_le_iff₀ ha]
  rw [abs_le]
  constructor <;> linarith

end P21481
