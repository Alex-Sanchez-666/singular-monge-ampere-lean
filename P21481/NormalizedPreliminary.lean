import P21481.HighBranchLinear
import P21481.LowHeightGrowthGap
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem normalized_preliminary (μ : Measure E) [μ.IsAddHaarMeasure]
    (dir : AlexandrovDirichlet μ) (cmp : AlexandrovZeroComparison μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E)
    (modulus : InteriorSchauderModulus E) (spec : SphericalHarmonicSeparation E)
    (alex : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (bl : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E) :
    let d := Module.finrank ℝ E
    let κ := 1+(d:ℝ)⁻¹
    let W := modelRadial (E := E) d (μ.real (ball (0:E) 1))
    let γ := 1 - ((d:ℝ)+1)⁻¹
    ∃ ξ ∈ Ioo (0:ℝ) γ, κ < (γ-ξ)⁻¹ ∧
      ∃ e > (0:ℝ), ∃ C > (0:ℝ), ∀ ε ∈ Icc (0:ℝ) e, ∀ u : EntirePotential μ, u.Pinched ε →
        (∀ x : E, x ≠ 0 → ∀ p ∈ slopes univ u.f x,
          |u.f x - W x| / ‖x‖^κ + ‖p-gradient W x‖ / ‖x‖^((d:ℝ)⁻¹) ≤ C*ε) ∨
        (∃ B > (0:ℝ), ∀ᶠ s in atTop, μ.real (sectionAt univ u.f s) ≤ B*s^(γ-ξ)) ∧
        ∃ c > (0:ℝ), ∀ᶠ R : ℝ in atTop, ∃ x ∈ sphere (0:E) R, c*R^((γ-ξ)⁻¹) < u.f x := by
  intro d κ W γ
  obtain ⟨ξ,hξ,hk,e,he,hl⟩ := low_height_growth_gap μ alex bl bm hd
  obtain ⟨δ,hδ,C,hC,hh⟩ := high_branch_linear μ dir cmp reg sch modulus spec alex bl bm hd
  refine ⟨ξ,hξ,hk,min e δ,lt_min he hδ,C,hC,?_⟩
  intro ε hε u hu
  obtain ⟨h1,h2⟩ := le_min_iff.mp hε.2
  by_cases hp : ∃ c > (0:ℝ), ∀ s > 0, c ≤ u.P s
  · exact Or.inl (hh ε ⟨hε.1,h2⟩ u hu hp)
  push Not at hp
  obtain ⟨t,ht,ht'⟩ := hp _ (mul_pos (by norm_num : (0:ℝ) < 1-1/3) (radial_functional_pos μ hd))
  obtain ⟨⟨B,hB,hv⟩,hg⟩ := hl u (hu.mono h1) t ht ht'.le
  exact Or.inr ⟨⟨B,hB,(eventually_ge_atTop t).mono hv⟩,hg⟩

end P21481
