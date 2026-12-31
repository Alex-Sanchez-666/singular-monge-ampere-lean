import P21481.SoftPositionDerivative
import P21481.SoftPositionTrace
import P21481.SoftRadialError
import P21481.AngularTraceAE
import Mathlib.Analysis.InnerProductSpace.Trace
open TopologicalSpace Metric Set Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem soft_position_energy {g : E → ℝ} {y : E} (hp : 0 < g y)
    (hd : DifferentiableAt ℝ g y) {η : ℝ} (hη : 0 < η)
    (C L : E →ₗ[ℝ] E) (hc : C.IsSymmetric) (hi : ∀ v, L (C v) = v) {b : ℝ}
    (hr : ⟪gradient g y,L (gradient g y)⟫ = g y ^ (2-b) / (b*(b-1))) :
    let J := (fderiv ℝ (fun z => (g z)⁻¹ • z) y).toLinearMap
    let Q := (fderiv ℝ (fun z => (g z + η)⁻¹ • z) y).toLinearMap
    J (L (gradient g y)) = 0 →
    LinearMap.trace ℝ E (Q.comp (L.comp (LinearMap.adjoint Q))) =
      (g y / (g y + η))^2 * LinearMap.trace ℝ E (J.comp (L.comp (LinearMap.adjoint J))) +
      softRadialError b η (g y) * ‖(g y)⁻¹ • y‖^2 := by
  intro J Q hj
  have hs : L.IsSymmetric := by
    have hin : Function.Injective C := (show Function.LeftInverse L C from hi).injective
    have hu := LinearMap.injective_iff_surjective.mp hin
    intro v w
    obtain ⟨x,rfl⟩ := hu v
    obtain ⟨z,rfl⟩ := hu w
    rw [hi,hi]
    exact (hc x z).symm
  rw [soft_position_trace J L Q (gradient g y) ((g y)⁻¹ • y) (g y / (g y + η))
    (η / (g y + η)^2) hs hj (soft_position_derivative hp hd hη),hr]
  rfl

end P21481
