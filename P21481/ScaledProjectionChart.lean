import P21481.SelfadjointProjectionFactor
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
theorem scaled_projection_chart (Q : E →L[ℝ] E)
    (hs : LinearMap.adjoint Q.toLinearMap = Q.toLinearMap) {a : ℝ} (ha : 0 < a) :
    let W := LinearMap.range Q.toLinearMap
    ∃ T : W ≃ₗ[ℝ] W, (∀ z : W, (T z:E) = a • Q z) ∧
      ∀ x : E, (T (W.orthogonalProjectionOnto x) : E) = a • Q x := by
  intro W
  obtain ⟨hf,hi⟩ := selfadjoint_projection_factor Q hs
  let L : W →ₗ[ℝ] W := a • (Q.toLinearMap.rangeRestrict.comp W.subtype)
  have hin : Function.Injective L := by
    intro x y he
    have he' : a • Q x = a • Q y := congrArg Subtype.val he
    exact hi (smul_right_injective E ha.ne' he')
  refine ⟨L.linearEquivOfInjective hin rfl,fun _ => rfl,?_⟩
  intro x
  exact congrArg (fun y : E => a • y) (hf x)

end P21481
