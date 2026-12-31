import P21481.LimitGradientLaw
import P21481.ProjectedWeightShape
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
theorem open_projection (W : Submodule ℝ E) (T : W ≃ₗ[ℝ] W) {D : Set E} (ho : IsOpen D) :
    IsOpen ((T ∘ W.orthogonalProjectionOnto) '' D) := by
  obtain ⟨e,he⟩ := projection_coordinates W T
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨⟨z,q⟩,rfl⟩ := e.surjective x
  rw [Function.comp_apply,he]
  have ht : Continuous (fun t : W => e (t,q)) :=
    e.continuous.comp (continuous_id.prodMk continuous_const)
  filter_upwards [ht.continuousAt (x := z) (ho.mem_nhds hx)] with t ht'
  exact ⟨e (t,q),ht',he t q⟩

end P21481
