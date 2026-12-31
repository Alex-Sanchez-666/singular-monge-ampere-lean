import P21481.LowHeightGrowthGap
import P21481.QualitativeStability
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [Nontrivial E]

theorem qualitative_growth_gap (μ : Measure E) [μ.IsAddHaarMeasure]
    (alex : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (bl : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E) :
    ∃ a > 1 + (Module.finrank ℝ E:ℝ)⁻¹,
      ∀ η > (0:ℝ), ∃ e > (0:ℝ), ∀ u : EntirePotential μ, u.Pinched e →
        (∃ c > (0:ℝ), ∀ᶠ R : ℝ in atTop, ∃ x ∈ sphere (0:E) R, c*R^a < u.f x) ∨
        (∀ x : E, x ≠ 0 →
          |u.f x - modelRadial (Module.finrank ℝ E) (μ.real (ball (0:E) 1)) x| /
            ‖x‖ ^ (1+(Module.finrank ℝ E:ℝ)⁻¹) < η) := by
  obtain ⟨ξ,_,hξ,r,hr,h⟩ := low_height_growth_gap μ alex bl bm hd
  refine ⟨_,hξ,?_⟩
  intro η hη
  obtain ⟨e,he,hs⟩ := qualitative_stability μ alex bl bm hd hη
  refine ⟨min r e,lt_min hr he,?_⟩
  intro u hu
  by_cases hl : ∃ t > (0:ℝ), u.P t ≤ (1-1/3)*radialFunctional μ
  · obtain ⟨t,ht,hl⟩ := hl
    exact Or.inl (h u (hu.mono (min_le_left _ _)) t ht hl).2
  · push Not at hl
    exact Or.inr (hs u (hu.mono (min_le_right _ _))
      ⟨_,mul_pos (by norm_num : (0:ℝ) < 1-1/3) (radial_functional_pos μ hd),
        fun t ht => (hl t ht).le⟩)

end P21481
