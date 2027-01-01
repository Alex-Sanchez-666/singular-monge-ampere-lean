import P21481.SphereMaximumLimit
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

theorem scaled_sphere_maximizer [Nontrivial E] {f : E → ℝ} (hf : Continuous f) (R : ℝ) :
    ∃ x : E, ‖x‖ = 1 ∧ (0 < R → f (R • x) = sphereMaximum f R) := by
  obtain ⟨e,he⟩ := exists_norm_eq E zero_le_one
  by_cases h : 0 < R
  · have hm : R • e ∈ sphere (0:E) R := by
      rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg h.le,he,mul_one]
    obtain ⟨z,hz,hmax⟩ := (isCompact_sphere (0:E) R).exists_isMaxOn ⟨_,hm⟩ hf.continuousOn
    have hmax' : IsGreatest (f '' sphere (0:E) R) (f z) :=
      ⟨⟨z,hz,rfl⟩,by rintro _ ⟨x,hx,rfl⟩; exact hmax hx⟩
    refine ⟨R⁻¹ • z,?_,fun _ => ?_⟩
    · rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr h).le,
        mem_sphere_zero_iff_norm.mp hz,inv_mul_cancel₀ h.ne']
    rw [smul_inv_smul₀ h.ne',sphereMaximum,hmax'.csSup_eq]
  exact ⟨e,he,fun hr => (h hr).elim⟩

end P21481
