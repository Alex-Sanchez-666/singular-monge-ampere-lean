import P21481.ScaleMeasure
import P21481.VolumeFactor
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

open scoped Pointwise

omit [Nontrivial E] in
theorem projected_dilation (D : E ≃ₗ[ℝ] E) {R : ℝ} (hR : 0 < R) :
    ((singularRadialMeasure μ).map D).map (fun x => R • x) =
      ENNReal.ofReal R⁻¹ • (singularRadialMeasure μ).map D := by
  have hm : Measurable D := D.toContinuousLinearEquiv.continuous.measurable
  ext A hA
  have he : D ⁻¹' ((fun x => R • x) ⁻¹' A) = R⁻¹ • (D ⁻¹' A) := by
    ext x
    constructor
    · intro hx
      refine mem_smul_set.mpr ⟨R • x,?_,inv_smul_smul₀ hR.ne' x⟩
      rw [mem_preimage,map_smul]
      exact hx
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_smul_set.mp hx
      simp only [mem_preimage,map_smul,smul_inv_smul₀ hR.ne']
      exact hy
  rw [Measure.map_apply (measurable_const_smul R) hA,
    Measure.map_apply hm (measurable_const_smul R hA),he,
    radial_smul μ (inv_pos.mpr hR) (hm hA),Measure.smul_apply,smul_eq_mul,Measure.map_apply hm hA]
end P21481
