import P21481.MovingHeightLimit
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [Nontrivial E]

theorem moving_potential_limit (μ : Measure E) [μ.IsAddHaarMeasure]
    (alex : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (bl : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E)
    (u : ℕ → EntirePotential μ) {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (hu : ∀ i, (u i).Pinched (ε i))
    (hl : ∀ i, ∃ c > (0:ℝ), ∀ s > 0, c ≤ (u i).P s)
    (t : ℕ → ℝ) (ht : ∀ i, 0 < t i) :
    TendstoLocallyUniformly (fun i x =>
      (u i).f (t i ^ (1-((Module.finrank ℝ E:ℝ)+1)⁻¹) • x) / t i)
      (modelRadial (Module.finrank ℝ E) (μ.real (ball (0:E) 1))) atTop := by
  let K := fun i v => entireSection (u i).convex (u i).nonneg (t i * v)
  have hk (i v) (hv : 0 < v) : (K i v:Set E) = sectionAt univ (u i).f (t i*v) :=
    entireSection_coe _ _ (mul_pos (ht i) hv)
  have hk1 (i) : K i 1 = entireSection (u i).convex (u i).nonneg (t i) := by simp [K]
  let β := ((Module.finrank ℝ E:ℝ)+1)⁻¹
  have hm := moving_height_limit μ alex bl bm hd u he hu hl
  have hp := (radial_functional_pos μ hd).ne'
  have hdy (n : ℤ) : Tendsto (fun i => (u i).P (t i * 2^n) / (u i).P (t i)) atTop (𝓝 1) := by
    have hh :=
      (hm (fun i => t i * 2^n) (fun i => mul_pos (ht i) (by positivity))).div (hm t ht) hp
    rw [div_self hp] at hh
    exact hh
  exact (plateau_lemma μ alex bl bm hd (fun i => (u i).f) t ht (fun i => (u i).convex)
    (fun i => (u i).nonneg) (fun i => (u i).zero) (fun i => (u i).ν) (fun i => (u i).mass)
    K hk (β := β) (γ := 1-β) rfl rfl (fun n => by
      simp only [hk1]
      exact hdy n) he hu).2.2

end P21481
