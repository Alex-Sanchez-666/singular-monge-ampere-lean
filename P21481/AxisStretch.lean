import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ} {X : Set E} {x y : E}
open scoped InnerProductSpace

noncomputable def axisStretch (K : Submodule ℝ E) (r : ℝ) : E →ₗ[ℝ] E :=
  LinearMap.id + (r-1) • K.starProjection.toLinearMap

theorem axisStretch_apply (K : Submodule ℝ E) (r : ℝ) (z : E) :
    axisStretch K r z = z + (r-1) • (K.orthogonalProjectionOnto z : E) := rfl

theorem axisStretch_det (K : Submodule ℝ E) (r : ℝ) :
    LinearMap.det (axisStretch K r) = r ^ Module.finrank ℝ K := by
  let e := K.prodEquivOfIsCompl _ K.isCompl_orthogonal
  let L := LinearMap.prodMap (r • (LinearMap.id : K →ₗ[ℝ] K))
    (LinearMap.id : Kᗮ →ₗ[ℝ] Kᗮ)
  have he : axisStretch K r = (e : (K × Kᗮ) →ₗ[ℝ] E) ∘ₗ L ∘ₗ
      (e.symm : E →ₗ[ℝ] (K × Kᗮ)) := by
    apply LinearMap.ext
    intro z
    obtain ⟨⟨p,q⟩,rfl⟩ := e.surjective z
    rw [axisStretch_apply,LinearMap.comp_apply,LinearMap.comp_apply,
      LinearEquiv.coe_coe,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    change (p:E) + (q:E) + (r-1) • (K.orthogonalProjectionOnto ((p:E)+(q:E)) : E) =
      r • (p:E) + (q:E)
    rw [map_add,K.orthogonalProjectionOnto_mem_subspace_eq_self,
      K.orthogonalProjectionOnto_apply_of_mem_orthogonal q.property,add_zero]
    module
  rw [he,LinearMap.det_conj]
  simp [L,LinearMap.det_prodMap,LinearMap.det_smul]
end P21481
