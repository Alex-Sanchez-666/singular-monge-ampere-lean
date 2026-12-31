import P21481.ProjectedConjugate
import P21481.Dyadic
import P21481.Contract
import P21481.SectionRankTail
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


theorem closed_sublevel_integral (ν : Measure E)
    {D : Set E} {G : E → ℝ} (ho : IsOpen D) (hc : ConvexOn ℝ D G)
    {w : E → ℝ≥0∞} (hw : ∀ z ∉ D, w z = 0) {v : ℝ} {K : Set E}
    (hk : MeasurableSet K)
    (he : K = {z | (z,v) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}}) :
    (∫⁻ z, {z | G z ≤ v}.indicator w z ∂ν) = ∫⁻ z in D ∩ K, w z ∂ν := by
  rw [← lintegral_indicator (ho.measurableSet.inter hk)]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ D
  · have hh : z ∈ K ↔ G z ≤ v := by
      rw [he]
      refine ⟨?_,fun h => subset_closure (show (z,v) ∈ {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}
        from ⟨hz,h⟩)⟩
      intro h
      obtain ⟨p,hp⟩ := slopes_nonempty ho hc hz
      have hs : closure {q : E × ℝ | q.1 ∈ D ∧ G q.1 ≤ q.2} ⊆
          {q : E × ℝ | G z + ⟪p,q.1-z⟫ ≤ q.2} := by
        apply closure_minimal _ (isClosed_le (continuous_const.add
          (continuous_const.inner (continuous_fst.sub continuous_const))) continuous_snd)
        rintro ⟨y,t⟩ ⟨hy,ht⟩
        exact (hp y hy).trans ht
      have hl : G z + ⟪p,z-z⟫ ≤ v := hs h
      simpa using hl
    simp [Set.indicator,hz,hh]
  simp [Set.indicator,hz,hw z hz]

end P21481
