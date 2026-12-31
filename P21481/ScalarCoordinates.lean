import P21481.ScalarSectionRadius
import P21481.ProjectedScaleTransfer
import P21481.SectionFunctionalScale
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped Pointwise ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem scalar_coordinates {t β γ : ℝ} (ht : 0 < t)
    (hβ : β = ((Module.finrank ℝ E:ℝ)+1)⁻¹) (hγ : γ = 1-β) :
    ∃ T L : E ≃ₗ[ℝ] E, (∀ x, T x = t ^ γ • x) ∧ (∀ x, L x = t ^ β • x) ∧
      (∀ x y, ⟪L y,T x⟫ = t * ⟪y,x⟫) ∧ volumeFactor L = t ^ γ := by
  let T := LinearEquiv.smulOfNeZero ℝ E (t ^ γ) (Real.rpow_pos_of_pos ht γ).ne'
  let L := LinearEquiv.smulOfNeZero ℝ E (t ^ β) (Real.rpow_pos_of_pos ht β).ne'
  refine ⟨T,L,fun _ => rfl,fun _ => rfl,?_,?_⟩
  · intro x y
    change ⟪t ^ β • y,t ^ γ • x⟫ = _
    rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← Real.rpow_add ht,
      show β + γ = 1 by linarith,Real.rpow_one]
  change |LinearMap.det ((t ^ β) • (LinearMap.id : E →ₗ[ℝ] E))| = _
  have he : β * (Module.finrank ℝ E:ℝ) = γ := by
    rw [hγ,hβ]
    field_simp
    ring
  rw [LinearMap.det_smul,LinearMap.det_id,mul_one,abs_of_pos (by positivity),
    ← Real.rpow_mul_natCast ht.le,he]

omit [FiniteDimensional ℝ E] in
theorem scalar_preimage (L : E ≃ₗ[ℝ] E) {r : ℝ} (hr : 0 < r)
    (hL : ∀ x, L x = r • x) (K : Set E) : L ⁻¹' K = r⁻¹ • K := by
  ext x
  rw [mem_preimage,hL,mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr.ne'),inv_inv]

end P21481
