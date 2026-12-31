import P21481.RestoreDensityBounds
import P21481.CriticalGrowthExcludesGap
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

open scoped ENNReal

/-- Preliminary rigidity, with a growth witness in the volume loss branch.
The threshold, exponent and constant are chosen before the density parameter. -/
theorem preliminary_rigidity (μ : Measure E) [μ.IsAddHaarMeasure]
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
      ∃ e > (0:ℝ), ∃ C > (0:ℝ), ∀ D > (0:ℝ), ∀ ε ∈ Icc (0:ℝ) e,
      ∀ u : EntirePotential μ, u.PinchedAt D ε →
        let b := D^((d:ℝ)⁻¹)
        (∀ x : E, x ≠ 0 → ∀ p ∈ slopes univ u.f x,
          |u.f x - (b • W) x| / ‖x‖^κ + ‖p-gradient (b • W) x‖ / ‖x‖^((d:ℝ)⁻¹) ≤ C*b*ε) ∨
        (∃ B > (0:ℝ), ∀ᶠ s in atTop, μ.real (sectionAt univ u.f s) ≤ B*s^(γ-ξ)) ∧
        ∃ c > (0:ℝ), ∀ᶠ R : ℝ in atTop, ∃ x ∈ sphere (0:E) R, c*R^((γ-ξ)⁻¹) < u.f x := by
  intro d κ W γ
  obtain ⟨ξ,hξ,hk,e,he,C,hC,h⟩ := normalized_preliminary μ dir cmp reg sch modulus spec alex bl bm hd
  refine ⟨ξ,hξ,hk,e,he,C,hC,?_⟩
  intro D hD ε hε u hu b
  have hb : 0 < b := by unfold b; positivity
  have hd' : 0 < d := by unfold d; omega
  have heq : b^d = D := Real.rpow_inv_natCast_pow hD.le hd'.ne'
  obtain ⟨v,hv,hf⟩ := normalize_density hb heq hu
  rw [hf]
  rcases h ε hε v hv with hl | ⟨hl,c,hc,hg⟩
  · exact Or.inl (restore_linear_bound hd' hb hl)
  refine Or.inr ⟨restore_section_loss μ hb hl,b*c,by positivity,?_⟩
  filter_upwards [hg] with R hR
  obtain ⟨x,hx,hx'⟩ := hR
  refine ⟨x,hx,?_⟩
  rw [mul_assoc]
  exact mul_lt_mul_of_pos_left hx' hb

theorem exact_critical_rigidity (μ : Measure E) [μ.IsAddHaarMeasure]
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
    ∀ D > (0:ℝ), ∀ u : EntirePotential μ,
      u.ν = ENNReal.ofReal D • singularRadialMeasure μ →
      (∃ M : ℝ, ∀ᶠ R : ℝ in atTop, ∀ x ∈ sphere (0:E) R, u.f x ≤ M*R^κ) →
      u.f = D^((d:ℝ)⁻¹) • W := by
  intro d κ W D hD u hu hg
  obtain ⟨_,_,hk,e,he,C,_,h⟩ := preliminary_rigidity μ dir cmp reg sch modulus spec alex bl bm hd
  have hp : u.PinchedAt D 0 := by
    intro S _
    simp [hu,Measure.smul_apply]
  have hl := (h D hD 0 ⟨le_rfl,he.le⟩ u hp).resolve_right
    (fun h' => critical_growth_excludes_gap hk hg h'.2)
  funext x
  by_cases hx : x = 0
  · have hk' : 0 < κ := by unfold κ; positivity
    have h0 : W 0 = 0 := by
      unfold W modelRadial
      rw [norm_zero,Real.zero_rpow hk'.ne',mul_zero,zero_div]
    simp [hx,u.zero,h0]
  obtain ⟨p,hp'⟩ := slopes_nonempty isOpen_univ u.convex (mem_univ x)
  have ht := hl x hx p hp'
  rw [mul_zero] at ht
  have hq := (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (by positivity))).trans ht
  rw [div_le_iff₀ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _),zero_mul] at hq
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hq)

end P21481
