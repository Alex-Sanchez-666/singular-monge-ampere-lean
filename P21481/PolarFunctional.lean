import P21481.PlateauLemma
import P21481.PositiveFamily
import P21481.ProjectedPlateauRound
import P21481.RoundViewScale
import P21481.ProjectedEquation
import P21481.DyadicRoundSections
import P21481.PlateauScale
import P21481.ScalarRoundLimit
import P21481.ScalarPlateauLimits
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable [Nontrivial E]

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem entire_section_compact {f : E → ℝ} (hc : ConvexOn ℝ univ f)
    (hn : ∀ z, 0 ≤ f z) (v : ℝ) :
    IsCompact (sectionAt univ f (max 0 v)) ∧ (sectionAt univ f (max 0 v)).Nonempty := by
  refine ⟨sectionAt_isCompact one_pos (le_max_left _ _) (subset_univ _)
    ((hc.continuousOn isOpen_univ).mono (subset_univ _)),0,?_⟩
  intro z _
  rw [inner_zero_left]
  exact (sub_nonpos.mpr (hn z)).trans (le_max_left _ _)

noncomputable def entireSection {f : E → ℝ} (hc : ConvexOn ℝ univ f)
    (hn : ∀ z, 0 ≤ f z) (v : ℝ) : NonemptyCompacts E :=
  ⟨⟨_,(entire_section_compact hc hn v).1⟩,(entire_section_compact hc hn v).2⟩

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem entireSection_coe {f : E → ℝ} (hc : ConvexOn ℝ univ f)
    (hn : ∀ z, 0 ≤ f z) {v : ℝ} (hv : 0 < v) :
    (entireSection hc hn v:Set E) = sectionAt univ f v := by
  change sectionAt univ f (max 0 v) = _
  rw [max_eq_right hv.le]

noncomputable def polarFunctional (μ ν : Measure E) {f : E → ℝ}
    (hc : ConvexOn ℝ univ f) (hn : ∀ z, 0 ≤ f z) (v : ℝ) : ℝ :=
  let β := ((Module.finrank ℝ E:ℝ)+1)⁻¹
  sectionFunctional μ ν f (entireSection hc hn v) β (1-β) v

noncomputable def radialFunctional (μ : Measure E) : ℝ :=
  let β := ((Module.finrank ℝ E:ℝ)+1)⁻¹
  let ω := μ.real (ball (0:E) 1)
  let q := (((Module.finrank ℝ E:ℝ)+1) / ω) ^ β
  sectionFunctional μ (singularRadialMeasure μ) (modelRadial (Module.finrank ℝ E) ω)
    (compactRound E q) β (1-β) 1

end P21481
