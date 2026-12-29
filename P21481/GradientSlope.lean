import P21481.RankUnique
import P21481.Support
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Gradient.Basic
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}

theorem gradient_measurable [MeasurableSpace E] [BorelSpace E] (f : E → ℝ) :
    Measurable (gradient f) := by
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ f)

theorem gradient_eq_slope {D : Set E} (ho : IsOpen D) {x p : E} (hx : x ∈ D)
    (hd : DifferentiableAt ℝ u x) (hp : p ∈ slopes D u x) :
    gradient u x = p := by
  have hm : IsLocalMin (fun y => u y - ⟪p,y⟫) x := by
    filter_upwards [ho.mem_nhds hx] with z hz
    change u x - ⟪p,x⟫ ≤ u z - ⟪p,z⟫
    have h := hp z hz
    rw [inner_sub_right] at h
    linarith
  have h := sub_eq_zero.mp (hm.hasFDerivAt_eq_zero
    (hd.hasFDerivAt.sub (innerSL ℝ p).hasFDerivAt))
  change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u x) = p
  rw [h]
  exact (InnerProductSpace.toDual ℝ E).symm_apply_apply p

theorem gradient_slope {D : Set E} (ho : IsOpen D) (hc : ConvexOn ℝ D u)
    {x : E} (hx : x ∈ D) (hd : DifferentiableAt ℝ u x) :
    gradient u x ∈ slopes D u x := by
  obtain ⟨p,hp⟩ := slopes_nonempty ho hc hx
  rwa [gradient_eq_slope ho hx hd hp]
end P21481
