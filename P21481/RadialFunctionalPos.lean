import P21481.EntirePotential
import P21481.IntegratedVolumeLower
open MeasureTheory Set Metric
open scoped ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
theorem EntirePotential.P_nonneg {μ : Measure E} (u : EntirePotential μ) {t : ℝ} (ht : 0 < t) :
    0 ≤ u.P t := by
  have hg : 0 ≤ 1 - ((Module.finrank ℝ E:ℝ)+1)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by simp))
  unfold P polarFunctional sectionFunctional heightValue
  try dsimp only
  positivity

theorem radial_functional_pos (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : 1 < Module.finrank ℝ E) : 0 < radialFunctional μ := by
  let ω := μ.real (ball (0:E) 1)
  let U := modelRadial (E := E) (Module.finrank ℝ E) ω
  have hω : 0 < ω := ENNReal.toReal_pos (ne_of_gt (measure_ball_pos μ 0 zero_lt_one))
    measure_ball_ne_top
  obtain ⟨_,hn,_,hs⟩ := model_radial_sections (E := E) (Nat.zero_lt_of_lt hd) hω
  have hp : 0 < μ (sectionAt univ U 1) := by
    unfold U
    rw [hs 1 one_pos]
    exact measure_closedBall_pos μ _ (by positivity)
  have hf : μ (sectionAt univ U 1) ≠ ∞ := by
    unfold U
    rw [hs 1 one_pos]
    exact measure_closedBall_lt_top.ne
  have hi : 0 < (∫⁻ w in Ioo (0:ℝ) 1, μ (sectionAt univ U w)).toReal := by
    apply ENNReal.toReal_pos
    · exact (lt_of_lt_of_le (by positivity) (integrated_volume_lower μ hn one_pos)).ne'
    · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hf ENNReal.ofReal_ne_top)
        (integrated_volume_bound μ U)
  have hg : 0 ≤ 1 - ((Module.finrank ℝ E:ℝ)+1)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by simp))
  unfold radialFunctional sectionFunctional heightValue
  try dsimp only
  apply mul_pos (by positivity)
  exact add_pos_of_pos_of_nonneg (div_pos hi one_pos) (by positivity)

end P21481
