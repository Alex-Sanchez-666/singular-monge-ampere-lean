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


variable {D : Set E} {G : E → ℝ} (hb : FiniteConjugate D G)
include hb

omit [MeasurableSpace E] [BorelSpace E] in
theorem open_conjugate_iff (ho : IsOpen D) (hc : ConvexOn ℝ D G)
    {x y : E} (hy : y ∈ D) :
    y ∈ slopes univ (openConjugate D G) x ↔ x ∈ slopes D G y := by
  refine ⟨?_,fun h => (open_conjugate_pair hb hy h).2⟩
  intro hs z hz
  obtain ⟨p,hp⟩ := slopes_nonempty ho hc hy
  have h := hs p (mem_univ _)
  rw [(open_conjugate_pair hb hy hp).1,inner_sub_right] at h
  rw [real_inner_comm _ x,inner_sub_left]
  linarith [open_conjugate_lower hb x hz]

omit [MeasurableSpace E] [BorelSpace E] in
theorem open_conjugate_range (ho : IsOpen D) (hc : ConvexOn ℝ D G) (hne : D.Nonempty) :
    D ⊆ slopeImage univ (openConjugate D G) univ ∧
    slopeImage univ (openConjugate D G) univ ⊆ closure D := by
  constructor
  · intro y hy
    obtain ⟨x,hx⟩ := slopes_nonempty ho hc hy
    exact ⟨x,mem_univ _,(open_conjugate_pair hb hy hx).2⟩
  rintro p ⟨x,_,hp⟩
  by_contra hn
  obtain ⟨f,b,hf,hb'⟩ := geometric_hahn_banach_closed_point hc.1.closure isClosed_closure hn
  let v := (InnerProductSpace.toDual ℝ E).symm f
  have he (z : E) : ⟪z,v⟫ = f z := by
    rw [real_inner_comm v z,InnerProductSpace.toDual_symm_apply]
  let : Nonempty D := hne.to_subtype
  have hu : openConjugate D G (x+v) ≤ openConjugate D G x + b := by
    apply ciSup_le
    intro z
    rw [inner_add_right,he]
    linarith [open_conjugate_lower hb x z.property,hf z (subset_closure z.property)]
  have hk := hp (x+v) (mem_univ _)
  rw [add_sub_cancel_left,he] at hk
  linarith

end P21481
