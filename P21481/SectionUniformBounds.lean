import P21481.SectionUniformDepth
import P21481.SectionInteriorGap
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u ρ : E → ℝ} {D : Set E} {x z p : E} {r R : ℝ}

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {a b : ℝ}

theorem section_uniform_bounds (ha : 0 < a) (b : ℝ) (hr : 0 < r) (hR : 0 < R) :
    ∃ M δ K : ℝ, 0 < M ∧ 0 < δ ∧ 0 < K ∧
    ∀ (z : E) (D : Set E) (u f : E → ℝ), IsOpen D →
      D ⊆ ball z R → ZeroBoundaryConvex D u →
      (∀ y ∈ D, a ≤ f y ∧ f y ≤ b) →
      (∀ A ⊆ D, MeasurableSet A →
        μ (slopeImage D u A) = ∫⁻ y in A, ENNReal.ofReal (f y) ∂μ) →
      (∀ y ∈ D, -M ≤ u y ∧ u y ≤ 0) ∧
      ∀ x : E, ball x (2*r) ⊆ D →
        u x ≤ -δ ∧ ∀ p ∈ slopes D u x, ‖p‖ ≤ K := by
  obtain ⟨M,hM,hm⟩ := section_uniform_depth μ hR b
  obtain ⟨δ,hδ,hg⟩ := section_interior_gap μ ha hr
  refine ⟨M,δ,M/r,hM,hδ,by positivity,?_⟩
  intro w S v f ho hout hv hf he
  have hd := hm w S v f ho hout hv (fun y hy => (hf y hy).2)
    (he S Subset.rfl ho.measurableSet)
  have hn := fun y hy => (hd y hy).2
  refine ⟨hd,?_⟩
  intro y hi
  have hb : closedBall y r ⊆ S := (closedBall_subset_ball (by linarith : r < 2*r)).trans hi
  refine ⟨hg y S v f hi hv.1 hn (fun t ht => (hf t ht).1)
    (he _ (ball_subset_closedBall.trans hb) measurableSet_ball),?_⟩
  intro q hq
  apply (le_div_iff₀ hr).mpr
  linarith [section_slope_depth hn hr hb hq,(hd y (hb (mem_closedBall_self hr.le))).1]
end P21481
