import P21481.Liouville
import P21481.MedianCriticalGrowth
open MeasureTheory Set Metric Filter Topology ProbabilityTheory
open scoped ENNReal Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

variable [NeZero (Module.finrank ℝ E)]

theorem median_rigidity
    (dir : AlexandrovDirichlet μ) (cmp : AlexandrovZeroComparison μ)
    (reg : AlexandrovInteriorHalf μ) (sch : InteriorSchauderHalf E)
    (modulus : InteriorSchauderModulus E) (spec : SphericalHarmonicSeparation E)
    (ae : ∀ W : Submodule ℝ E, AlexandrovExpansion (Measure.addHaar : Measure W))
    (be : ∀ W : Submodule ℝ E, ScalarBrascampLieb (Measure.addHaar : Measure W))
    (alex : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, AlexandrovExpansion (Measure.addHaar : Measure V))
    (bl : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, ScalarBrascampLieb (Measure.addHaar : Measure V))
    (bm' : ∀ W : Submodule ℝ E, ∀ V : Submodule ℝ W, OpenBrunnMinkowski (Measure.addHaar : Measure V))
    (bm : ∀ W : Submodule ℝ E, OpenBrunnMinkowski (Measure.addHaar : Measure W))
    (hd : 1 < Module.finrank ℝ E)
    {U : EntirePotential μ} {b : ℝ} (hb : 0 < b)
    (hm : U.ν = ENNReal.ofReal b⁻¹ • singularRadialMeasure μ)
    (hg : ∃ L > (0:ℝ), ∀ z, U.f z ≤ L*‖z‖^(1+1/(Module.finrank ℝ E:ℝ))) :
    U.f = (b⁻¹)^((Module.finrank ℝ E:ℝ)⁻¹) •
      modelRadial (Module.finrank ℝ E) (μ.real (ball (0:E) 1)) := by
  obtain ⟨e,he,C,_,h⟩ := liouville μ dir cmp reg sch modulus spec ae be alex bl bm' bm hd
  have hu : U.PinchedAt b⁻¹ 0 := by
    intro S _
    simp [hm,Measure.smul_apply]
  obtain ⟨hA,_,hR⟩ := h b⁻¹ (by positivity) 0 ⟨le_rfl,he.le⟩ U hu
  obtain ⟨L,_,hl⟩ := hg
  exact (hR rfl (hA.resolve_right (critical_growth_excludes_fast U.convex U.nonneg hl))).1
end P21481
