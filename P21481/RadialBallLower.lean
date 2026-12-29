import P21481.RadialBounds
open MeasureTheory
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ} {X : Set E} {x y : E}

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
theorem radial_ball_lower (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ m : ℝ, 0 < m ∧ ∀ A : Set E, MeasurableSet A → A ⊆ ball (0:E) 1 →
      ENNReal.ofReal m * μ A ≤ singularRadialMeasure μ A := by
  let d := (Module.finrank ℝ E : ℝ)
  let m := (d * μ.real (ball (0:E) 1))⁻¹
  have hd : 1 ≤ d := by unfold d; exact_mod_cast (show 1 ≤ Module.finrank ℝ E from Module.finrank_pos)
  have hm : 0 < μ.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_ne_top
  have hp : 0 < m := inv_pos.mpr (mul_pos (by linarith) hm)
  refine ⟨m,hp,?_⟩
  intro A hA hs
  change _ ≤ μ.withDensity (fun x => ENNReal.ofReal (m * ‖x‖ ^ (1-d))) A
  rw [withDensity_apply _ hA,← setLIntegral_const]
  apply lintegral_mono_ae
  have hn : ∀ᵐ z ∂μ, z ≠ 0 := by simp [ae_iff]
  filter_upwards [ae_restrict_mem hA,ae_restrict_of_ae hn] with z hz hne
  have hz' : ‖z‖ ≤ 1 := by simpa using (mem_ball.mp (hs hz)).le
  apply ENNReal.ofReal_le_ofReal
  apply le_mul_of_one_le_right hp.le
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (norm_pos_iff.mpr hne) hz' (by linarith)
end P21481
