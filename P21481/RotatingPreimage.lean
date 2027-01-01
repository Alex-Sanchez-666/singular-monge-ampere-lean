import P21481.UniformDeterminantGrowth
import P21481.UniformLongGrowth
import P21481.LateAxisEntry
import P21481.ChartProjectedMember
import P21481.UniformThinTest
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace Pointwise InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem rotating_preimage (f : E → ℝ) (R : E ≃ₗᵢ[ℝ] E) (L : E ≃ₗ[ℝ] E) (t : ℝ) :
    (L.trans R.symm.toLinearEquiv) ⁻¹' sectionAt univ (f ∘ R) t =
      L ⁻¹' sectionAt univ f t := by
  have hpair (x y : E) : ⟪R.toLinearEquiv y,R.toLinearEquiv x⟫ = 1 * ⟪y,x⟫ := by
    rw [one_mul]
    exact R.inner_map_map y x
  have hsec : sectionAt univ (f ∘ R) t = R ⁻¹' sectionAt univ f t := by
    simpa only [preimage_univ,div_one,one_mul,Function.comp_def] using!
      sectionAt_coord_change R.toLinearEquiv R.toLinearEquiv one_pos hpair univ f t
  rw [hsec]
  ext x
  change R (R.symm (L x)) ∈ sectionAt univ f t ↔ L x ∈ sectionAt univ f t
  rw [R.apply_symm_apply]

end P21481
