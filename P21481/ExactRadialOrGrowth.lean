import P21481.QualitativeGrowthGap
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [Nontrivial E]

theorem exact_radial_or_growth (μ : Measure E) [μ.IsAddHaarMeasure]
    (alex : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (bl : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E) :
    ∃ a > 1 + (Module.finrank ℝ E:ℝ)⁻¹,
      ∀ u : EntirePotential μ, u.ν = singularRadialMeasure μ →
        u.f = modelRadial (Module.finrank ℝ E) (μ.real (ball (0:E) 1)) ∨
        ∃ c > (0:ℝ), ∀ᶠ R : ℝ in atTop, ∃ x ∈ sphere (0:E) R, c*R^a < u.f x := by
  obtain ⟨a,ha,h⟩ := qualitative_growth_gap μ alex bl bm hd
  refine ⟨a,ha,?_⟩
  intro u hu
  have hp : u.Pinched 0 := by
    intro S _
    simp [hu]
  by_cases hno : ∃ c > (0:ℝ), ∀ᶠ R : ℝ in atTop, ∃ x ∈ sphere (0:E) R, c*R^a < u.f x
  · exact Or.inr hno
  left
  funext x
  by_cases hx : x = 0
  · have hω : 0 < μ.real (ball (0:E) 1) :=
      ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_ne_top
    rw [hx,u.zero,(model_radial_sections (E := E) (Nat.zero_lt_of_lt hd) hω).2.2.1]
  by_contra hne
  have hη := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) (1+(Module.finrank ℝ E:ℝ)⁻¹))
  obtain ⟨e,he,he'⟩ := h _ hη
  exact (lt_irrefl _) ((he' u (hp.mono he.le)).resolve_left hno x hx)

end P21481
