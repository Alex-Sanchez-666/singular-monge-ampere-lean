import P21481.PropagationInHeight
import P21481.HeightIteration
import P21481.UniformHeightBound
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [Nontrivial E]

theorem uniform_height_control (μ : Measure E) [μ.IsAddHaarMeasure]
    (alex : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (bl : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E)
    {δ : ℝ} (hdp : 0 < δ) (hds : δ < 1/2) :
    ∃ e > (0:ℝ), ∀ u : EntirePotential μ, u.Pinched e →
      (∀ t > 0, u.P t < (1+δ)*radialFunctional μ) ∧
      ((∃ c > (0:ℝ), ∀ s > 0, c ≤ u.P s) →
        ∀ t > 0, |u.P t - radialFunctional μ| < δ * radialFunctional μ) := by
  obtain ⟨A,hA,q,⟨hq,hq'⟩,e,he,hs⟩ := propagation_in_height μ alex bl bm hd hdp hds
  obtain ⟨C,hC⟩ := uniform_height_bound μ
  have hp := radial_functional_pos μ hd
  refine ⟨min e (1/2),lt_min he (by norm_num),?_⟩
  intro u hu
  have h := hs u _ (min_le_left _ _) hu
  have hupper := reverse_growth_impossible (zero_lt_one.trans hA)
    (show 1 < 1+q by linarith) (show 0 < (1+δ)*radialFunctional μ by positivity)
    (hC u (hu.mono (min_le_right _ _))) (fun s h' => (h s h').2)
  refine ⟨hupper,?_⟩
  rintro ⟨c,hc,hl⟩ t ht
  have hlow := forward_decay_impossible (zero_lt_one.trans hA)
    (show 0 ≤ 1-q by linarith) (by linarith)
    (show 0 ≤ (1-δ)*radialFunctional μ from mul_nonneg (by linarith) hp.le)
    hc hl (fun s h' => (h s h').1) t ht
  rw [abs_lt]
  constructor <;> linarith [hupper t ht]

end P21481
