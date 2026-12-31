import Mathlib.Analysis.InnerProductSpace.Adjoint
import P21481.OpenProjection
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
theorem projected_gradient_at (W : Submodule ℝ E) (T : W ≃ₗ[ℝ] W)
    {D : Set E} (ho : IsOpen D) {f : E → ℝ} {G : W → ℝ}
    (hg : ∀ x ∈ D, f x = G (T (W.orthogonalProjectionOnto x)))
    (hc : ConvexOn ℝ ((T ∘ W.orthogonalProjectionOnto) '' D) G)
    {x : E} (hx : x ∈ D) (hf : DifferentiableAt ℝ f x)
    (hd : DifferentiableAt ℝ G (T (W.orthogonalProjectionOnto x))) :
    gradient f x =
      (LinearMap.adjoint T.toLinearMap (gradient G (T (W.orthogonalProjectionOnto x))) : E) := by
  have hp := gradient_slope (open_projection W T ho) hc ⟨x,hx,rfl⟩ hd
  apply gradient_eq_slope ho hx hf
  intro y hy
  have hh := hp _ ⟨y,hy,rfl⟩
  rw [hg x hx,hg y hy,← W.inner_orthogonalProjectionOnto_eq_of_mem_left
    (LinearMap.adjoint T.toLinearMap (gradient G (T (W.orthogonalProjectionOnto x)))) (y-x),
    LinearMap.adjoint_inner_left,map_sub,map_sub]
  exact hh

end P21481
