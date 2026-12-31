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


omit [MeasurableSpace E] [BorelSpace E] in
theorem zero_slope_epigraph {D : Set E} {G : E → ℝ}
    (hc : ConvexOn ℝ D G) (hne : D.Nonempty) (hn : ∀ y ∈ D, 0 ≤ G y)
    (hz : openConjugate D G 0 = 0) {z : E} (hs : z ∈ slopes univ (openConjugate D G) 0) :
    (z,(0:ℝ)) ∈ closure {p : E × ℝ | p.1 ∈ D ∧ G p.1 ≤ p.2} := by
  by_contra h
  obtain ⟨f,b,hf,hb⟩ := geometric_hahn_banach_closed_point hc.convex_epigraph.closure
    isClosed_closure h
  let g := f.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let x := (InnerProductSpace.toDual ℝ E).symm g
  have he (y : E) : ⟪y,x⟫ = f (y,0) := by
    rw [real_inner_comm x y,InnerProductSpace.toDual_symm_apply]
    rfl
  let a := |f (0,1)| + 1
  have ha : 0 < a := by unfold a; positivity
  let : Nonempty D := hne.to_subtype
  have hu : openConjugate D G (a⁻¹ • x) ≤ a⁻¹ * b := by
    apply ciSup_le
    intro y
    rw [real_inner_smul_right,he]
    have hy := hf ((y:E),G y) (subset_closure ⟨y.property,le_rfl⟩)
    rw [show ((y:E),G y) = ((y:E),0) + G y • ((0:E),(1:ℝ)) by simp,
      map_add,map_smul,smul_eq_mul] at hy
    have hl : -a ≤ f (0,1) := by unfold a; linarith [neg_le_abs (f (0,1))]
    have hle : f (y,0) ≤ b + a * G y := by
      linarith [mul_le_mul_of_nonneg_right hl (hn y y.property)]
    have hh := mul_le_mul_of_nonneg_left hle (inv_pos.mpr ha).le
    rw [mul_add,inv_mul_cancel_left₀ ha.ne'] at hh
    exact sub_le_iff_le_add.mpr hh
  have hh := hs (a⁻¹ • x) (mem_univ _)
  rw [hz,zero_add,sub_zero,real_inner_smul_right,he] at hh
  exact (mul_lt_mul_of_pos_left hb (inv_pos.mpr ha)).not_ge (hh.trans hu)

end P21481
