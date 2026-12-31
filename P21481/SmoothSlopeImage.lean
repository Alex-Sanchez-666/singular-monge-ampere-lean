import P21481.ModelRadialMass
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import P21481.JacobianSmooth
open MeasureTheory Set Filter Metric Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem gradient_c_one {V : E → ℝ} {x : E} (h : ContDiffAt ℝ 2 V x) :
    ContDiffAt ℝ 1 (gradient V) x :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp x
    (h.fderiv_right (m := 1) (by norm_num))

theorem smooth_slope_image {D A : Set E} {V : E → ℝ} (ho : IsOpen D)
    (hc : ConvexOn ℝ D V) (hd : ∀ x ∈ D, ContDiffAt ℝ 2 V x) (ha : A ⊆ D) :
    slopeImage D V A = gradient V '' A := by
  ext p
  constructor
  · rintro ⟨x,hx,hp⟩
    exact ⟨x,hx,gradient_eq_slope ho (ha hx) ((hd x (ha hx)).differentiableAt (by norm_num)) hp⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨x,hx,gradient_slope ho hc (ha hx) ((hd x (ha hx)).differentiableAt (by norm_num))⟩

end P21481
