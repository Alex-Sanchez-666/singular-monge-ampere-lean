import P21481.SectionReplacementLimit
import P21481.EllipticOfDensity
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]


theorem section_point_elliptic {k K : ℝ} (hu : FrozenSectionModel μ D u k)
    (hx : x ∈ D) (hc : ContDiffAt ℝ 2 u x) (ha : 0 < a) (hak : a ≤ k)
    (hK : 0 < K) (hb : ‖fderiv ℝ (gradient u) x‖ ≤ K) :
    let J := fderiv ℝ (gradient u) x
    J.det = k ∧ J.toLinearMap.IsSymmetric ∧ ∀ y,
      a / K^(Module.finrank ℝ E - 1) * ‖y‖^2 ≤ ⟪J y,y⟫ ∧ ⟪J y,y⟫ ≤ K*‖y‖^2 := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hu.1.mem_nhds hx) (hc.eventually (by norm_num)))
  have hi : ball x r ⊆ D := fun _ hy => (hs hy).1
  apply elliptic_of_density μ isOpen_ball (hu.2.1.1.subset hi (convex_ball x r))
    (fun _ hy => (hs hy).2) (f:=fun _ => k) _ (mem_ball_self hr) continuousAt_const ha hak hK hb
  intro A hA hm
  rw [slopeImage_restrict hu.2.1.1 hi (by rwa [isOpen_ball.interior_eq]),
    hu.2.2.2 A (hA.trans hi) hm,setLIntegral_const]
end P21481
