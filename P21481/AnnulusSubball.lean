import P21481.RadialAnnulusQuadratic
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem annulus_subball {ρ : ℝ} (hp : 0 < ρ) {x : E} {r : ℝ} (hr : 0 < r)
    (hx : ∀ y ∈ ball x r, ‖y‖ ∈ Ioo (1/2:ℝ) 2) :
    let τ := min 1 (ρ/2)
    ball x (τ*r) ⊆ ball x r ∧ ball x (τ*r) ⊆ ball x ρ := by
  intro τ
  have hr' : r ≤ ‖x‖ := by
    by_contra! h
    have hz := (hx 0 (by simpa [mem_ball] using h)).1
    rw [norm_zero] at hz
    norm_num at hz
  have h2 := hr'.trans (hx x (mem_ball_self hr)).2.le
  refine ⟨ball_subset_ball (mul_le_of_le_one_left hr.le (min_le_left _ _)),ball_subset_ball ?_⟩
  exact (mul_le_mul_of_nonneg_right (show τ ≤ ρ/2 from min_le_right _ _) hr.le).trans
    (by nlinarith)

end P21481
