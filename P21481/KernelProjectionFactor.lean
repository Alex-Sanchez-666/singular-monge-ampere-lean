import P21481.AxisStretch
import P21481.ScaleMeasure
open MeasureTheory Measure Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem kernel_projection_factor (Q : E →L[ℝ] E) :
    let V := (LinearMap.ker Q.toLinearMap)ᗮ
    (∀ x, Q (V.orthogonalProjectionOnto x) = Q x) ∧
    Module.finrank ℝ V = Module.finrank ℝ (LinearMap.range Q.toLinearMap) ∧
    Function.Injective (fun v : V => Q v) := by
  let K := LinearMap.ker Q.toLinearMap
  let V := Kᗮ
  refine ⟨?_,?_,?_⟩
  · intro x
    have hh : x - V.starProjection x ∈ K := by
      simpa only [V,Submodule.orthogonal_orthogonal] using V.sub_starProjection_mem_orthogonal x
    have hz : Q (x - V.starProjection x) = 0 := hh
    rw [map_sub,sub_eq_zero] at hz
    exact hz.symm
  · have h := K.finrank_add_finrank_orthogonal
    have h' := Q.toLinearMap.finrank_range_add_finrank_ker
    unfold K at h
    omega
  · intro x y h
    have hk : (x:E) - (y:E) ∈ K := by
      change Q ((x:E)-(y:E)) = 0
      rw [map_sub,sub_eq_zero]; exact h
    have ho : (x:E) - (y:E) ∈ V := V.sub_mem x.property y.property
    exact Subtype.ext (sub_eq_zero.mp (show (x:E) - (y:E) ∈ (⊥ : Submodule ℝ E) from
      K.isCompl_orthogonal.disjoint.le_bot (show (x:E) - (y:E) ∈ K ⊓ V from ⟨hk,ho⟩)))
end P21481
