import P21481.HeightWeight
import P21481.GapMassBound
import P21481.NormalizedFunctionalLimit
import P21481.VolumeFactor
open TopologicalSpace MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open scoped InnerProductSpace
omit [MeasurableSpace E] [BorelSpace E] in
theorem projection_coordinates (W : Submodule ℝ E) (T : W ≃ₗ[ℝ] W) :
    ∃ e : (W × Wᗮ) ≃L[ℝ] E, ∀ z q, T (W.orthogonalProjectionOnto (e (z,q))) = z := by
  let L := T.symm.prodCongr (LinearEquiv.refl ℝ Wᗮ)
  let e := L.trans (W.prodEquivOfIsCompl _ W.isCompl_orthogonal)
  refine ⟨e.toContinuousLinearEquiv,?_⟩
  intro z q
  change T (W.orthogonalProjectionOnto ((T.symm z : E) + (q:E))) = z
  rw [map_add,W.orthogonalProjectionOnto_mem_subspace_eq_self,
    W.orthogonalProjectionOnto_apply_of_mem_orthogonal q.property,add_zero,T.apply_symm_apply]

end P21481
