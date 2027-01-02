import P21481.DirPushMass
import P21481.Restriction
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set E} {u f : E → ℝ}
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The given Alexandrov data on a neighborhood induce a finite Borel
measure on the domain. We keep the original ambient Haar measure. -/
theorem dir_source_measure {S D : Set E} (hS : IsOpen S) (hb : Bornology.IsBounded S)
    (hn : S.Nonempty) (ho : IsOpen D) (hs : closure S ⊆ D)
    (hc : ConvexOn ℝ D u) :
    ∃ ν : Measure E, IsFiniteMeasure ν ∧ ν Sᶜ = 0 ∧
      ∀ A ⊆ S, MeasurableSet A → ν A = μ (slopeImage D u A) := by
  have hk := hb.isCompact_closure
  obtain ⟨L,hl,_,hsl,hld⟩ := exists_compact_closed_between hk ho hs
  have hne : L.Nonempty := hn.mono (subset_closure.trans (hsl.trans interior_subset))
  have hu := (hc.continuousOn ho).mono hld
  let σ := μ.map (gradient (openConjugate L u))
  have hm : σ S ≠ ∞ :=
    measure_ne_top_of_subset subset_closure (dir_push_finite μ hl hne hu hk hsl)
  refine ⟨σ.restrict S,⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hm⟩,
    ?_,?_⟩
  · rw [Measure.restrict_apply hS.measurableSet.compl,compl_inter_self,measure_empty]
  intro A ha hA
  have hsub := ha.trans (subset_closure.trans hsl)
  unfold σ
  rw [Measure.restrict_apply hA,inter_eq_self_of_subset_left ha,
    dir_push_mass μ hl hne hu hA,inter_eq_self_of_subset_left (hsub.trans interior_subset),
    slopeImage_restrict hc hld hsub]
end P21481
