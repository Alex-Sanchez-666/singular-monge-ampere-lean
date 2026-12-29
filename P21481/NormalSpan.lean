import P21481.NormalCollapse
import P21481.Normalize
open Set Metric Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {D : Set E} {u : E → ℝ}

omit [FiniteDimensional ℝ E] in
theorem normalized_contact_iff {m x : E} (hz : (0:E) ∈ D)
    (hm : m ∈ slopes D u 0) (hx : x ∈ D) :
    normalized u m x = 0 ↔ m ∈ slopes D u x := by
  have hh := hm x hx
  rw [sub_zero] at hh
  unfold normalized
  constructor
  · intro he z hz'
    have h := hm z hz'
    rw [sub_zero] at h
    rw [inner_sub_right]
    linarith
  intro h
  have he := h 0 hz
  rw [zero_sub,inner_neg_right] at he
  linarith

omit [FiniteDimensional ℝ E] in
theorem normal_span_ball (X : Set E) (m : E) :
    Submodule.span ℝ (ball (0:E) 1 ∩ outerNormals X m) =
      Submodule.span ℝ (outerNormals X m) := by
  refine le_antisymm (Submodule.span_mono inter_subset_right) (Submodule.span_le.mpr ?_)
  intro x hx
  let r := (‖x‖ + 1)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hb : r • x ∈ ball (0:E) 1 := by
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hr.le]
    unfold r
    rw [inv_mul_lt_iff₀ (by positivity),mul_one]
    exact lt_add_one _
  have hn : r • x ∈ outerNormals X m := by
    intro z hz
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hr.le (hx z hz)
  have hs : r • x ∈ Submodule.span ℝ (ball (0:E) 1 ∩ outerNormals X m) :=
    Submodule.subset_span ⟨hb,hn⟩
  change x ∈ Submodule.span ℝ (ball (0:E) 1 ∩ outerNormals X m)
  simpa only [inv_smul_smul₀ hr.ne'] using
    (Submodule.span ℝ (ball (0:E) 1 ∩ outerNormals X m)).smul_mem r⁻¹ hs
end P21481
