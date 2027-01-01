import P21481.PlaneFiberUnique
import P21481.PlaneStrictConvex
import P21481.NormalizedAlternatives
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ}

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem plane_entire_strict (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : Module.finrank ℝ E = 2)
    (u : EntirePotential μ) {D : ℝ} (hD : 0 < D)
    (hu : u.ν = ENNReal.ofReal D • singularRadialMeasure μ) :
    StrictConvexOn ℝ univ u.f ∧ DifferentiableAt ℝ u.f 0 := by
  have hm (A : Set E) (hA : MeasurableSet A) : μ (slopeImage univ u.f A) =
      ENNReal.ofReal D * singularRadialMeasure μ A := by
    rw [← u.mass A hA,hu,Measure.smul_apply,smul_eq_mul]
  have hma : ComparableMA μ univ u.f := by
    refine ⟨D,D,1,hD,le_rfl,one_pos,subset_univ _,?_⟩
    intro A _ hA
    rw [hm A hA]
    exact ⟨le_rfl,le_rfl⟩
  have hs := (plane_origin_rigidity μ hd u.convex u.zero u.nonneg hma).2
  exact ⟨plane_strict_convex u.convex
    (fun hx hz => plane_fiber_unique μ hd u.convex u.zero u.nonneg hD hm hx hz),
    (hasFDerivAt_of_slopes_singleton isOpen_univ (mem_univ _) u.convex hs).differentiableAt⟩

end
end P21481
