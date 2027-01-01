import P21481.SectionInteriorRank
import P21481.ShortPlane
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem translate_of_full_projection (V : Submodule ℝ E) {D : Set E}
    (hc : Convex ℝ D) (hp : ∀ v : V, ∃ y ∈ D, V.orthogonalProjectionOnto y = v)
    {R : ℝ} (hr : 0 < R) (hb : ∀ y ∈ D, ‖y - V.starProjection y‖ ≤ R)
    {x : E} (hx : x ∈ closure D) (v : V) : x + (v:E) ∈ closure D := by
  rw [← closure_closure (s:=D),Metric.mem_closure_iff]
  intro ε hε
  let M := R + ‖x‖
  have hM : 0 < M := by unfold M; positivity
  let b := min 1 (ε/2/M)
  have h1 : b ≤ 1 := min_le_left _ _
  have h0 : 0 < b := lt_min one_pos (by positivity)
  obtain ⟨y,hy,he⟩ := hp (b⁻¹ • v)
  have hp' : V.starProjection y = b⁻¹ • (v:E) := congrArg V.subtype he
  refine ⟨(1-b) • x + b • y,hc.closure hx (subset_closure hy) (sub_nonneg.mpr h1)
    h0.le (by ring),?_⟩
  have heq : (1-b) • x + b • y - (x + (v:E)) = b • (y - V.starProjection y - x) := by
    rw [hp',smul_sub,smul_sub,smul_inv_smul₀ h0.ne',sub_smul,one_smul]
    abel
  rw [dist_comm,dist_eq_norm,heq,norm_smul,Real.norm_of_nonneg h0.le]
  calc
    _ ≤ b*M := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (hb y hy) le_rfl)) h0.le
    _ ≤ ε/2 := (le_div_iff₀ hM).mp (min_le_right _ _)
    _ < ε := half_lt_self hε

end P21481
