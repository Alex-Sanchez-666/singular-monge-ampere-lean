import P21481.ScaleMeasure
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

theorem cancel_chart (W : Submodule ℝ E)
    (T : W ≃ₗ[ℝ] W) {ξ η : Measure W}
    (he : ξ.map (fun z : W => (T z:E)) = η.map (fun z : W => (T z:E))) : ξ = η := by
  have hf : Measurable (fun z : W => (T z:E)) :=
    (continuous_subtype_val.comp T.toLinearMap.continuous_of_finiteDimensional).measurable
  have hg : Measurable (T.symm ∘ W.orthogonalProjectionOnto) :=
    (T.symm.toLinearMap.continuous_of_finiteDimensional.comp W.orthogonalProjectionOnto.continuous).measurable
  have hh := congrArg (Measure.map (T.symm ∘ W.orthogonalProjectionOnto)) he
  rw [Measure.map_map hg hf,Measure.map_map hg hf,
    show (T.symm ∘ W.orthogonalProjectionOnto) ∘ (fun z : W => (T z:E)) = id by
      funext z
      simp [W.orthogonalProjectionOnto_mem_subspace_eq_self],Measure.map_id,Measure.map_id] at hh
  exact hh

end P21481
