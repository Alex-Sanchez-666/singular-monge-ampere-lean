import P21481.DirectionAcceleration
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped ContDiff

omit [FiniteDimensional ℝ E] in
theorem angular_second {θ : E} (hθ : ‖θ‖ = 1) (v : E) (r : ℝ)
    {Z : E → ℝ} (hz : ContDiffAt ℝ 2 Z (r • θ)) :
    let y := fun z : E => r • (‖z‖⁻¹ • z)
    let a := ⟪v,θ⟫
    let w := r • (v - a • θ)
    lineSecond (Z ∘ y) θ v = lineSecond Z (r • θ) w +
      lineFirst Z (r • θ) (-((2*a) • w + (‖v‖^2-a^2) • (r • θ))) := by
  intro y a w
  have ht : θ ≠ 0 := norm_pos_iff.mp (by rw [hθ]; norm_num)
  have hy : ContDiffAt ℝ ∞ y θ :=
    contDiffAt_const.smul (((contDiffAt_norm ℝ ht).inv (norm_ne_zero_iff.mpr ht)).smul contDiffAt_id)
  have hy' : y θ = r • θ := by simp [y,hθ]
  have hZ : ContDiffAt ℝ 2 Z (y θ) := by rw [hy']; exact hz
  have h1 := curve_line_jet_two (hZ.comp θ (hy.of_le (by simp))) v
  have h2 := curve_jet_two_comp (curve_line_jet hy v) (Z := Z) (by simpa using hZ)
  have h := (curveJet_unique h1 h2 (EventuallyEq.rfl)).2
  obtain ⟨h3,h4⟩ := direction_acceleration hθ v r
  change fderiv ℝ y θ v = w at h3
  change fderiv ℝ (fderiv ℝ y) θ v v = -((2*a) • w + (‖v‖^2-a^2) • (r • θ)) at h4
  simpa only [zero_smul,add_zero,hy',h3,h4] using h

end P21481
