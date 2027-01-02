import P21481.SectionChartDensity
import P21481.SectionStrictSolution
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]


theorem section_frozen_chart (L : E ≃ₗ[ℝ] E) (c : E) {k : ℝ} (hk : 0 < k)
    (ho : IsOpen D) (hu : ZeroBoundaryConvex D u)
    (hd : Bornology.IsBounded (cutChart L c '' D))
    (hm : ∀ A ⊆ D, MeasurableSet A → μ (slopeImage D u A) = ENNReal.ofReal k * μ A) :
    let T := cutChart L c
    let t := volumeFactor L ^ (2/(Module.finrank ℝ E:ℝ))
    let V := fun y => t * u (T.symm y)
    IsOpen (T '' D) ∧ ZeroBoundaryConvex (T '' D) V ∧ StrictConvexOn ℝ (T '' D) V ∧
    ∀ A ⊆ T '' D, MeasurableSet A → μ (slopeImage (T '' D) V A) = ENNReal.ofReal k * μ A := by
  intro T t V
  have ht : 0 < t := by have := volumeFactor_pos L; unfold t; positivity
  have hop := T.isOpenMap D ho
  have hV := section_chart_trace L c hu ht
  have he := section_chart_density μ L c (u:=u) (D:=D) (f:=fun _ => k) (by
    intro A hs hA
    rw [hm A hs hA,setLIntegral_const])
  refine ⟨hop,hV,section_strict_solution μ hop hd hV hk hk (f:=fun _ => k)
    (fun _ _ => ⟨le_rfl,le_rfl⟩) he,?_⟩
  intro A hs hA
  exact (he A hs hA).trans (setLIntegral_const _ _)
end P21481
