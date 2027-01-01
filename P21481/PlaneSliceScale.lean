import P21481.PlaneLogDiameter
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
open scoped InnerProductSpace Pointwise

theorem plane_slice_scale [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} {b : ℝ} (hb : 0 < b)
    (V : Submodule ℝ E) (κ : Measure V) [κ.IsAddHaarMeasure] (t : ℝ) :
    κ.real (V.subtype ⁻¹' sectionAt univ (b • f) t) =
      b^(Module.finrank ℝ V)*κ.real (V.subtype ⁻¹' sectionAt univ f (t/b)) := by
  rw [scaled_section hb]
  have he (S : Set E) : V.subtype ⁻¹' (b • S) = b • (V.subtype ⁻¹' S) := by
    ext x
    constructor
    · rintro ⟨y,hy,hyx⟩
      refine ⟨b⁻¹ • x,?_,smul_inv_smul₀ hb.ne' x⟩
      change b⁻¹ • (x:E) ∈ S
      change b • y = (x:E) at hyx
      rwa [← hyx,inv_smul_smul₀ hb.ne']
    rintro ⟨y,hy,rfl⟩
    exact ⟨(y:E),hy,rfl⟩
  rw [he,measureReal_def,κ.addHaar_smul_of_nonneg hb.le,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),measureReal_def]
end P21481
