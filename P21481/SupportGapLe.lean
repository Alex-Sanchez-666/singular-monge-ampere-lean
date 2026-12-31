import P21481.ProjectionRigidityOfMoment
import P21481.RayCutMoment
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem support_gap_le {B : ℝ → NonemptyCompacts E} {t : ℝ} (ht : 0 < t)
    (hc : Convex ℝ (B t : Set E)) {y p : E} (hy : y ∈ interior (B t : Set E))
    (hp : p ∈ slopes (heightDomain B) (limitHeight B) y) :
    bodyGain (B t) p 0 - ⟪y,p⟫ ≤ t - limitHeight B y := by
  obtain ⟨z,hz,he⟩ := (bodyGain_greatest (B t) p 0).1
  have hi : z ∈ closure (interior (B t : Set E)) := by
    rw [hc.closure_interior_eq_closure_of_nonempty_interior ⟨y,hy⟩]
    exact subset_closure hz
  have hsub : interior (B t : Set E) ⊆ {x | limitHeight B y + ⟪p,x-y⟫ ≤ t} := by
    intro x hx
    have hh : limitHeight B x ≤ t := csInf_le
      (show BddBelow {w : ℝ | 0 < w ∧ x ∈ (B w : Set E)} from ⟨0,fun _ h => h.1.le⟩)
      (show t ∈ {w : ℝ | 0 < w ∧ x ∈ (B w : Set E)} from ⟨ht,interior_subset hx⟩)
    exact (hp x ⟨t,ht,hx⟩).trans hh
  have hz' : limitHeight B y + ⟪p,z-y⟫ ≤ t :=
    closure_minimal hsub (isClosed_le (by fun_prop) continuous_const) hi
  rw [inner_sub_right,real_inner_comm z p,real_inner_comm y p] at hz'
  change ⟪z,p⟫ - 0 = _ at he
  linarith

end P21481
