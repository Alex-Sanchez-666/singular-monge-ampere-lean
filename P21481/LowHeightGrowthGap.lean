import P21481.PropagationInHeight
import P21481.SectionVolumeLoss
import P21481.GrowthOfVolumeLoss
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [Nontrivial E]

theorem low_height_growth_gap (μ : Measure E) [μ.IsAddHaarMeasure]
    (alex : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (bl : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E) :
    let γ := 1 - ((Module.finrank ℝ E:ℝ)+1)⁻¹
    ∃ ξ ∈ Ioo (0:ℝ) γ, 1 + (Module.finrank ℝ E:ℝ)⁻¹ < (γ-ξ)⁻¹ ∧
      ∃ e > (0:ℝ), ∀ u : EntirePotential μ, u.Pinched e → ∀ t > 0,
        u.P t ≤ (1-1/3)*radialFunctional μ →
        (∃ C > (0:ℝ), ∀ s ≥ t, μ.real (sectionAt univ u.f s) ≤ C*s^(γ-ξ)) ∧
        ∃ c > (0:ℝ), ∀ᶠ R : ℝ in atTop, ∃ x ∈ sphere (0:E) R, c*R^((γ-ξ)⁻¹) < u.f x := by
  intro γ
  have hdp : 0 < (Module.finrank ℝ E:ℝ) := by exact_mod_cast (show 0 < Module.finrank ℝ E by omega)
  have hg : 0 < γ := by
    unfold γ
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  have hk : 1 + (Module.finrank ℝ E:ℝ)⁻¹ = γ⁻¹ := by
    have h : γ = (Module.finrank ℝ E:ℝ) / ((Module.finrank ℝ E:ℝ)+1) := by
      unfold γ
      field_simp
      ring
    rw [h,inv_div]
    field_simp
  obtain ⟨A,hA,q,⟨hq,hq'⟩,e,he,hs⟩ := propagation_in_height μ alex bl bm hd
    (by norm_num : (0:ℝ) < 1/3) (by norm_num)
  let ξ := min (γ/2) (-Real.log (1-q) / Real.log A)
  have hb : 0 < 1-q := by linarith
  have hb' : 1-q < 1 := by linarith
  obtain ⟨hx,hx',hl⟩ := loss_exponent hA hb hb' hg
  have hp : 0 < γ-ξ := sub_pos.mpr hx'
  refine ⟨ξ,⟨hx,hx'⟩,?_,min e (1/2),lt_min he (by norm_num),?_⟩
  · rw [hk]
    simpa only [one_div] using one_div_lt_one_div_of_lt hp (sub_lt_self γ hx)
  intro u hu t ht ht'
  have hf := hs u _ (min_le_left _ _) hu
  have hh := section_volume_loss u hg rfl hx' hA hb hb'
    (mul_pos (by norm_num : (0:ℝ) < 1-1/3) (radial_functional_pos μ hd)) hl
    (fun s hs' => (hf s hs').1) ht ht'
  refine ⟨hh,?_⟩
  obtain ⟨C,hc,hv⟩ := hh
  exact growth_of_volume_loss u (hu.mono (min_le_right _ _)) hc ht hp hv

end P21481
