import P21481.ProjectionRigidityOfMoment
import P21481.RayCutMoment
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem height_layer_floor (B : ℝ → NonemptyCompacts E)
    (hm : MonotoneOn (fun v => (B v : Set E)) (Ioi 0)) {y : E} {t : ℝ}
    (ht : 0 < t) (hy : y ∈ (B t : Set E)) {s : ℝ}
    (hs : s = 0 ∨ (0 < s ∧ y ∉ (B s : Set E))) :
    s ≤ limitHeight B y := by
  refine le_csInf (show {v : ℝ | 0 < v ∧ y ∈ (B v : Set E)}.Nonempty from ⟨t,ht,hy⟩) ?_
  rintro w ⟨hw,hy'⟩
  rcases hs with rfl|⟨hs,hn⟩
  · exact hw.le
  exact le_of_not_gt fun h => hn (hm hw hs h.le hy')

end P21481
