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
theorem open_conjugate_origin {D : Set E} {G : E → ℝ}
    (hb : FiniteConjugate D G) (hn : ∀ y ∈ D, 0 ≤ G y) (hne : D.Nonempty)
    (hz : ∀ v > 0, ((0:E),v) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2}) :
    openConjugate D G 0 = 0 ∧ ∀ x, 0 ≤ openConjugate D G x := by
  let : Nonempty D := hne.to_subtype
  have hl (x : E) : 0 ≤ openConjugate D G x := by
    by_contra! h
    have hs : closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2} ⊆
        {p : E × ℝ | ⟪p.1,x⟫ - p.2 ≤ openConjugate D G x} := by
      apply closure_minimal _ (isClosed_le ((continuous_fst.inner continuous_const).sub
        continuous_snd) continuous_const)
      rintro ⟨y,v⟩ ⟨hy,hv⟩
      exact (sub_le_sub_left hv _).trans (open_conjugate_lower hb x hy)
    have hh : ⟪(0:E),x⟫ - (-openConjugate D G x / 2) ≤ openConjugate D G x :=
      hs (hz _ (by linarith : 0 < -openConjugate D G x / 2))
    rw [inner_zero_left] at hh
    linarith
  refine ⟨le_antisymm ?_ (hl 0),hl⟩
  apply ciSup_le
  intro y
  simpa using hn y y.property

end P21481
