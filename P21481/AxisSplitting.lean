import P21481.SequenceAxisSplit
import P21481.UniformDeterminantGrowth
import P21481.UniformLongGrowth
import P21481.LateAxisEntry
import P21481.ChartProjectedMember
import P21481.UniformThinTest
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable [Nontrivial E] [NeZero (Module.finrank ℝ E)] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Splitting for the normalized equation, with a fixed positive volume loss exponent.
The error threshold is independent of the solution, the loss prefactor and the frames. -/
theorem axis_splitting
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E) {ξ : ℝ} (hx : 0 < ξ) :
    ∃ e > (0:ℝ), ∀ ε ∈ Icc (0:ℝ) e, ∀ u : EntirePotential μ, u.Pinched ε →
      (∃ B > (0:ℝ), ∀ᶠ t : ℝ in atTop, μ.real (sectionAt univ u.f t) ≤
        B*t^(1 - ((Module.finrank ℝ E:ℝ)+1)⁻¹ - ξ)) → HasAxisSplit u.f := by
  by_contra! h
  let e := fun n : ℕ => min (1/2:ℝ) (1/((n:ℝ)+1))
  have he (n) : 0 < e n := lt_min (by norm_num) (by positivity)
  choose ε hε u hp hl hbad using fun n => h (e n) (he n)
  have ht : Tendsto ε atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hε n).1)
      (fun n => (hε n).2.trans (min_le_right _ _))
  obtain ⟨n,hn⟩ := sequence_axis_split alex bl bm' bm hd hx u
    (fun n => (hε n).2.trans (min_le_left _ _)) ht hp hl
  exact hbad n hn

end P21481
