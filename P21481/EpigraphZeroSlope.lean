import P21481.OpenConjugate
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


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem epigraph_zero_slope {D : Set E} {G : E → ℝ}
    (hb : FiniteConjugate D G) (hz : openConjugate D G 0 = 0) {z : E}
    (hs : ∀ v > 0, (z,v) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}) :
    z ∈ slopes univ (openConjugate D G) 0 := by
  intro x _
  rw [hz,zero_add,sub_zero]
  by_contra! h
  have hu : closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2} ⊆
      {p : E × ℝ | ⟪p.1,x⟫ - p.2 ≤ openConjugate D G x} := by
    apply closure_minimal _ (isClosed_le ((continuous_fst.inner continuous_const).sub
      continuous_snd) continuous_const)
    rintro ⟨y,v⟩ ⟨hy,hv⟩
    exact (sub_le_sub_left hv _).trans (open_conjugate_lower hb x hy)
  let v := (⟪z,x⟫ - openConjugate D G x)/2
  have hh : ⟪z,x⟫ - v ≤ openConjugate D G x := hu (hs v (by unfold v; linarith))
  unfold v at hh
  linarith

end P21481
