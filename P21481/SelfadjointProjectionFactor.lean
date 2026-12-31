import P21481.KernelProjectionFactor
import Mathlib.Analysis.InnerProductSpace.Adjoint
import P21481.AxisStretch
import P21481.ScaleMeasure
open MeasureTheory Measure Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem selfadjoint_projection_factor (Q : E →L[ℝ] E)
    (hs : LinearMap.adjoint Q.toLinearMap = Q.toLinearMap) :
    let W := LinearMap.range Q.toLinearMap
    (∀ x, Q (W.orthogonalProjectionOnto x) = Q x) ∧
      Function.Injective (fun w : W => Q w) := by
  have h := kernel_projection_factor Q
  dsimp only at h
  have he : (LinearMap.ker Q.toLinearMap)ᗮ = LinearMap.range Q.toLinearMap := by rw [LinearMap.orthogonal_ker,hs]
  suffices aux : ∀ V : Submodule ℝ E, (LinearMap.ker Q.toLinearMap)ᗮ = V →
      (∀ x, Q (V.orthogonalProjectionOnto x) = Q x) ∧ Function.Injective (fun w : V => Q w) from aux _ he
  rintro V rfl
  exact ⟨h.1,h.2.2⟩
end P21481
