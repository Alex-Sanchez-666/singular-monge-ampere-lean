import P21481.ExactRadialOrGrowth
import P21481.LeastProjectedFull
import P21481.LateFamilyNonempty
import P21481.IntegratedVolumeLimit
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open TopologicalSpace
open scoped ENNReal Pointwise
variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

theorem radial_of_no_loss (μ : Measure E) [μ.IsAddHaarMeasure]
    (alex : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (bl : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E) (u : EntirePotential μ) (hp : u.Pinched 0)
    (hno : ∀ ξ > (0:ℝ), ¬ ∃ B > (0:ℝ), ∀ᶠ t : ℝ in atTop, μ.real (sectionAt univ u.f t) ≤
        B*t^(1 - ((Module.finrank ℝ E:ℝ)+1)⁻¹ - ξ)) :
    u.f = modelRadial (Module.finrank ℝ E) (μ.real (ball (0:E) 1)) := by
  obtain ⟨ξ,hξ,_,r,hr,h⟩ := low_height_growth_gap μ alex bl bm hd
  have hl (t : ℝ) (ht : 0 < t) : (1-1/3)*radialFunctional μ ≤ u.P t := by
    by_contra! hlt
    obtain ⟨C,hC,hb⟩ := (h u (hp.mono hr.le) t ht hlt.le).1
    exact hno ξ hξ.1 ⟨C,hC,eventually_atTop.2 ⟨t,hb⟩⟩
  funext x
  by_cases hx : x = 0
  · have hω : 0 < μ.real (ball (0:E) 1) :=
      ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_ne_top
    rw [hx,u.zero,(model_radial_sections (E := E) (Nat.zero_lt_of_lt hd) hω).2.2.1]
  by_contra hne
  have hη := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) (1+(Module.finrank ℝ E:ℝ)⁻¹))
  obtain ⟨e,he,hs⟩ := qualitative_stability μ alex bl bm hd hη
  exact (lt_irrefl _) (hs u (hp.mono he.le)
    ⟨_,mul_pos (by norm_num : (0:ℝ) < 1-1/3) (radial_functional_pos μ hd),hl⟩ x hx)

end P21481
