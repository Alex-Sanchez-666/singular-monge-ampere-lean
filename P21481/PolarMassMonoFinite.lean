import P21481.StrictPolarNested
import P21481.PolarMassRatio
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import P21481.LimitSupportMono
import P21481.NestedLimitSections
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem polar_mass_mono_finite (μ : Measure E) [μ.IsAddHaarMeasure]
    {u : ℕ → E → ℝ} (hn : ∀ i z, 0 ≤ u i z) (h0 : ∀ i, u i 0 = 0)
    (hc : ∀ i, ConvexOn ℝ univ (u i))
    {C : ℝ} (hb : ∀ i, sectionAt univ (u i) 1 ⊆ closedBall (0:E) C)
    (A : ℕ → ℝ → NonemptyCompacts E) (B : ℝ → NonemptyCompacts E)
    (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t)))
    {σ : ℕ → Measure E} {ρ α : Measure E} {W : Submodule ℝ E}
    (hs : CompactTestLimit σ ρ) (h : AngularRepresentation W ρ α)
    (hσ : ∀ i S, MeasurableSet S → σ i S = μ (slopeImage univ (u i) S))
    : MonotoneOn (polarMass α B) (Ioi 0) ∧ ∀ t > 0, polarMass α B t ≠ ∞ := by
  have H (t : ℝ) (ht : 0 < t) :=
    section_polar_limit μ hn h0 hc hb ht (fun i => ha i t ht) (hA t ht) hs h hσ
  constructor
  · intro s hs' t ht hst
    refine le_of_tendsto_of_tendsto (H s hs').1 (H t ht).1 ?_
    exact Eventually.of_forall fun i => measure_mono
      (strict_polar_nested (hn i) hs' hst (ha i s hs') (ha i t ht))
  intro t ht
  exact ne_top_of_le_ne_top (B t).isCompact.measure_lt_top.ne (H t ht).2

end P21481
