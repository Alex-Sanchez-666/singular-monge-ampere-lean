import P21481.HomogeneousPair
import P21481.GaugePosOnRay
import P21481.DyadicGauge
open TopologicalSpace Metric Set Filter Topology
open scoped Pointwise RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem support_convex_univ (K : NonemptyCompacts E) :
    ConvexOn ℝ univ (fun x => bodyGain K x 0) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb _
  obtain ⟨z,hz,he⟩ := (bodyGain_greatest K (a • x + b • y) 0).1
  have hh (u : E) : ⟪z,u⟫ ≤ bodyGain K u 0 := by
    simpa using (bodyGain_greatest K u 0).2 ⟨z,hz,rfl⟩
  dsimp only at he ⊢
  rw [← he,sub_zero,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    smul_eq_mul,smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hh x) ha) (mul_le_mul_of_nonneg_left (hh y) hb)

omit [FiniteDimensional ℝ E] in
theorem support_diff_direction (K : NonemptyCompacts E) {x : E} {r : ℝ} (hr : 0 < r)
    (hx : DifferentiableAt ℝ (fun u => bodyGain K u 0) x) :
    DifferentiableAt ℝ (fun u => bodyGain K u 0) (r⁻¹ • x) := by
  have h : DifferentiableAt ℝ (fun u => bodyGain K u 0) (r • (r⁻¹ • x)) := by
    rwa [smul_inv_smul₀ hr.ne']
  have he : (fun u => bodyGain K u 0) =
      fun u => r⁻¹ * bodyGain K (r • u) 0 := by
    funext u
    rw [bodyGain_radial K u hr.le,sub_zero,inv_mul_cancel_left₀ hr.ne']
  rw [he]
  exact (h.comp (r⁻¹ • x) (show DifferentiableAt ℝ (fun z : E => r • z) (r⁻¹ • x) by fun_prop)).const_mul _

end P21481
