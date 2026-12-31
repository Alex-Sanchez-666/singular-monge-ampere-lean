import P21481.OrthogonalPreimage
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped Pointwise
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem sphere_orthogonal_preserving (μ : Measure E) [μ.IsAddHaarMeasure]
    (R : E →ₗ[ℝ] E) (hr : ∀ x, ‖R x‖ = ‖x‖) :
    MeasurePreserving (fun θ : sphere (0:E) 1 =>
      (⟨R θ,by simp [hr]⟩ : sphere (0:E) 1)) μ.toSphere μ.toSphere := by
  let T := fun θ : sphere (0:E) 1 =>
    (⟨R θ,by simp [hr]⟩ : sphere (0:E) 1)
  have ht : Measurable T := by
    unfold T
    fun_prop
  refine ⟨ht,?_⟩
  change Measure.map T μ.toSphere = _
  ext s hs
  rw [Measure.map_apply ht hs,μ.toSphere_apply' (ht hs),μ.toSphere_apply' hs,
    ← orthogonal_preimage μ R hr (Ioo (0:ℝ) 1 • (Subtype.val '' s))]
  congr 2
  ext x
  constructor
  · rintro ⟨r,hr',_,⟨θ,hθ,rfl⟩,rfl⟩
    exact ⟨r,hr',R θ,⟨T θ,hθ,rfl⟩,(map_smul R r (θ:E)).symm⟩
  · rintro ⟨r,hr',_,⟨θ,hθ,rfl⟩,he⟩
    change r • (θ:E) = R x at he
    have hp := hr'.1
    have hu : R (r⁻¹ • x) = θ := by rw [map_smul,← he,inv_smul_smul₀ hp.ne']
    have hv : r⁻¹ • x ∈ sphere (0:E) 1 := by
      rw [mem_sphere,dist_zero_right,← hr,hu]
      simp
    let z : sphere (0:E) 1 := ⟨_,hv⟩
    have hz : T z = θ := Subtype.ext hu
    exact ⟨r,hr',_,⟨z,show T z ∈ s by rwa [hz],rfl⟩,smul_inv_smul₀ hp.ne' x⟩

end P21481
