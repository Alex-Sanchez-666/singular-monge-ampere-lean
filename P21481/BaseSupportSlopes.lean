import P21481.CylinderExactSplit
import P21481.ModelRadialMass
import P21481.NormalizeDensity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem baseSupport_zero_slopes {J : Set E} (hk : IsCompact J) (hc : Convex ℝ J)
    (hn : J.Nonempty) : slopes univ (baseSupport J) 0 = J := by
  have hz : baseSupport J 0 = 0 := by
    apply le_antisymm
    · apply csSup_le (hn.image _)
      rintro _ ⟨p,_,rfl⟩
      simp
    obtain ⟨p,hp⟩ := hn
    simpa using le_baseSupport hk hp (0:E)
  ext p
  constructor
  · intro h
    by_contra hnot
    obtain ⟨f,b,hf,hb⟩ := geometric_hahn_banach_closed_point hc hk.isClosed hnot
    let z := (InnerProductSpace.toDual ℝ E).symm f
    have he (q : E) : ⟪q,z⟫ = f q := by
      rw [real_inner_comm z q,InnerProductSpace.toDual_symm_apply]
    have hs := h z (mem_univ _)
    rw [hz,zero_add,sub_zero,he] at hs
    apply hb.not_ge
    refine hs.trans (csSup_le (hn.image _) ?_)
    rintro _ ⟨q,hq,rfl⟩
    exact (he q).trans_le (hf q hq).le
  intro hp z _
  rw [hz,zero_add,sub_zero]
  exact le_baseSupport hk hp z

end P21481
