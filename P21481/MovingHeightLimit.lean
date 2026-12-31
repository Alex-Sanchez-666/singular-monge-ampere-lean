import P21481.UniformHeightControl
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [Nontrivial E]

theorem moving_height_limit (μ : Measure E) [μ.IsAddHaarMeasure]
    (alex : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (bl : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E)
    (u : ℕ → EntirePotential μ) {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (hu : ∀ i, (u i).Pinched (ε i))
    (hl : ∀ i, ∃ c > (0:ℝ), ∀ s > 0, c ≤ (u i).P s)
    (t : ℕ → ℝ) (ht : ∀ i, 0 < t i) :
    Tendsto (fun i => (u i).P (t i)) atTop (𝓝 (radialFunctional μ)) := by
  have hp := radial_functional_pos μ hd
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let δ := min (1/4) (η / radialFunctional μ)
  have hd' : 0 < δ := lt_min (by norm_num) (div_pos hη hp)
  have hd'' : δ < 1/2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨e,he',h⟩ := uniform_height_control μ alex bl bm hd hd' hd''
  filter_upwards [he.eventually (gt_mem_nhds he')] with i hi
  rw [Real.dist_eq]
  exact lt_of_lt_of_le ((h _ ((hu i).mono (le_of_lt hi))).2 (hl i) _ (ht i))
    ((le_div_iff₀ hp).mp (min_le_right _ _))

end P21481
