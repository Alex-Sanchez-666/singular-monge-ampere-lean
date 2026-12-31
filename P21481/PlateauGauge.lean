import P21481.GaugeFromSublevels
import P21481.ClosedSublevelIntegral
import P21481.Views
open TopologicalSpace Metric Set Filter Topology
open scoped Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

open scoped RealInnerProductSpace

theorem plateau_gauge {D K : Set E} {G : E → ℝ} {β : ℝ}
    (ho : IsOpen D) (hc : ConvexOn ℝ D G) (hb : 0 < β)
    (he : ∀ v : ℝ, 0 < v → v ^ β • K =
      {z | (z,v) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}})
    {z : E} (hz : z ∈ D) (hn : 0 ≤ G z) :
    G z = gauge K z ^ β⁻¹ := by
  apply gauge_from_sublevels hn hb
  intro v hv
  rw [he v hv]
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

end P21481
