import P21481.SectionCompactness
import P21481.SectionLimitCompact
import P21481.DirMaximizer
import P21481.LocalAlexandrovLimit
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {D K A U : Set E} {u : E → ℝ}

theorem section_test_order {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [T2Space X] [LocallyCompactSpace X]
    {σ τ : ℕ → Measure X} {ρ ν : Measure X} [Measure.InnerRegular ρ] [Measure.OuterRegular ν]
    (hσ : CompactTestLimit σ ρ) (hτ : CompactTestLimit τ ν)
    {V : Set X} (ho : IsOpen V)
    (he : ∀ᶠ i in atTop, ∀ B ⊆ V, MeasurableSet B → σ i B ≤ τ i B)
    {B : Set X} (hs : B ⊆ V) (hb : MeasurableSet B) : ρ B ≤ ν B := by
  have hl : ρ.restrict V ≤ ν := by
    apply restrict_le_of_local_tests ho
    intro K hK _
    refine ⟨V,ho,hK,?_⟩
    intro g hg hc hn hz
    have hsub : Function.support (fun x => ENNReal.ofReal (g x)) ⊆ V := by
      intro x hx
      by_contra hh
      exact hx (by simp [hz x hh])
    apply le_of_tendsto_of_tendsto (hσ g hg hc hn) (hτ g hg hc hn)
    filter_upwards [he] with i hi
    rw [← setLIntegral_eq_of_support_subset (μ := σ i) hsub,
      ← setLIntegral_eq_of_support_subset (μ := τ i) hsub]
    apply lintegral_mono' _ le_rfl
    apply Measure.le_iff.mpr
    intro A hA
    rw [Measure.restrict_apply hA,Measure.restrict_apply hA]
    exact hi _ inter_subset_right (hA.inter ho.measurableSet)
  simpa only [Measure.restrict_apply hb,inter_eq_self_of_subset_left hs] using hl B
end P21481
