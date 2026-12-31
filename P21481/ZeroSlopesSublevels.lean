import P21481.ZeroSlopeEpigraph
import P21481.EpigraphZeroSlope
import P21481.FiberPush
import P21481.LimitGradientLaw
import P21481.ProjectedWeightShape
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open scoped InnerProductSpace


omit [MeasurableSpace E] [BorelSpace E] in
theorem zero_slopes_sublevels {D : Set E} {G : E → ℝ}
    (hc : ConvexOn ℝ D G) (hne : D.Nonempty) (hn : ∀ y ∈ D, 0 ≤ G y)
    (hb : FiniteConjugate D G) (hz : openConjugate D G 0 = 0) :
    slopes univ (openConjugate D G) 0 =
      {z : E | ∀ v > 0, (z,v) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}} := by
  ext z
  refine ⟨?_,fun h => epigraph_zero_slope hb hz h⟩
  intro h v hv
  let S := {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}
  have hs : closure S ⊆ (fun p : E × ℝ => (p.1,p.2 + v)) ⁻¹' closure S := by
    apply closure_minimal _ (isClosed_closure.preimage
      (continuous_fst.prodMk (continuous_snd.add continuous_const)))
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    exact subset_closure (show (y,t+v) ∈ S from ⟨hy,ht.trans (le_add_of_nonneg_right hv.le)⟩)
  have he : (z,0+v) ∈ closure S := hs (zero_slope_epigraph hc hne hn hz h)
  rwa [zero_add] at he

end P21481
