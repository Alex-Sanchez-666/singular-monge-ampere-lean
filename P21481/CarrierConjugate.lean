import P21481.CylinderRestriction
import P21481.OpenConjugate
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem carrier_conjugate_bound {H : E → ℝ} (V : Submodule ℝ E)
    (hf : FiniteConjugate (V : Set E) H)
    {p : E} (hp : p ∈ closure (slopeImage univ H (V : Set E))) (y : E) :
    ⟪y,p⟫ - H y ≤ openConjugate (V : Set E) H p := by
  have hc : Continuous (openConjugate (V : Set E) H) :=
    continuousOn_univ.mp ((open_conjugate_convex hf ⟨0,V.zero_mem⟩).continuousOn isOpen_univ)
  refine closure_minimal (t := {q : E | ⟪y,q⟫ - H y ≤ openConjugate (V : Set E) H q}) ?_
    (isClosed_le ((continuous_const.inner continuous_id).sub continuous_const) hc) hp
  rintro q ⟨x,hx,hq⟩
  have hs := hq y (mem_univ _)
  rw [inner_sub_right,← real_inner_comm q y,← real_inner_comm q x] at hs
  change ⟪y,q⟫ - H y ≤ _
  linarith [open_conjugate_lower hf q hx]

omit [FiniteDimensional ℝ E] in
theorem carrier_support_value {H : E → ℝ} (V : Submodule ℝ E)
    (hf : FiniteConjugate (V : Set E) H) {x q p : E} (hx : x ∈ V)
    (hq : q ∈ slopes univ H x) (he : ∀ y ∈ V, ⟪y,p⟫ = ⟪y,q⟫) :
    openConjugate (V : Set E) H p = ⟪x,p⟫ - H x := by
  let : Nonempty (V : Set E) := ⟨⟨0,V.zero_mem⟩⟩
  refine le_antisymm ?_ (open_conjugate_lower hf p hx)
  apply ciSup_le
  intro y
  have h := hq y (mem_univ _)
  rw [inner_sub_right,← real_inner_comm q (y:E),← real_inner_comm q x] at h
  rw [he _ y.property,he x hx]
  linarith

end P21481
