import P21481.MovingPotentialLimit
import P21481.RadialUnitScale
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [Nontrivial E]

theorem qualitative_stability (μ : Measure E) [μ.IsAddHaarMeasure]
    (alex : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (bl : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E)
    {η : ℝ} (hη : 0 < η) :
    ∃ e > (0:ℝ), ∀ u : EntirePotential μ, u.Pinched e →
      (∃ c > (0:ℝ), ∀ s > 0, c ≤ u.P s) → ∀ x : E, x ≠ 0 →
      |u.f x - modelRadial (Module.finrank ℝ E) (μ.real (ball (0:E) 1)) x| /
        ‖x‖ ^ (1+(Module.finrank ℝ E:ℝ)⁻¹) < η := by
  by_contra! bad
  let e := fun i : ℕ => 1 / ((i:ℝ)+1)
  have hp (i) : 0 < e i := by unfold e; positivity
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose u hu hl x hx hbad using fun i => bad (e i) (hp i)
  let t := fun i => ‖x i‖ ^ (1+(Module.finrank ℝ E:ℝ)⁻¹)
  have ht (i) : 0 < t i := Real.rpow_pos_of_pos (norm_pos_iff.mpr (hx i)) _
  have h := moving_potential_limit μ alex bl bm hd u he hu hl t ht
  have hs := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_sphere (0:E) 1)).mp (h.tendstoLocallyUniformlyOn)
  obtain ⟨i,hi⟩ := (Metric.tendstoUniformlyOn_iff.mp hs η hη).exists
  obtain ⟨y,hy,hx',hr⟩ := radial_unit_scale hd (μ.real (ball (0:E) 1)) (hx i)
  have hj := hi y hy
  change dist (modelRadial (Module.finrank ℝ E) (μ.real (ball (0:E) 1)) y)
    ((u i).f ((‖x i‖ ^ (1+(Module.finrank ℝ E:ℝ)⁻¹)) ^
      (1-((Module.finrank ℝ E:ℝ)+1)⁻¹) • y) / t i) < η at hj
  rw [dist_comm,Real.dist_eq,hx',hr] at hj
  unfold t at hj
  rw [← sub_div,abs_div,abs_of_pos (ht i)] at hj
  exact (hbad i).not_gt hj

end P21481
