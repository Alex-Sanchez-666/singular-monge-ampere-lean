import P21481.HessianAbsDetOfDensity
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace P21481
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Qualitative interior regularity for strictly convex Alexandrov solutions.
See De Philippis and Figalli, arXiv:1310.6167v1, Theorem 2.13.
Only the consequence for smooth positive densities on balls is used. -/
def StrictInteriorTwo (μ : Measure E) : Prop :=
  ∀ (x : E) (r : ℝ), 0 < r → ∀ (u ρ : E → ℝ),
    StrictConvexOn ℝ (ball x r) u →
    (∀ z ∈ ball x r, ContDiffAt ℝ 2 ρ z) →
    (∃ a b : ℝ, 0 < a ∧ ∀ z ∈ ball x r, a ≤ ρ z ∧ ρ z ≤ b) →
    (∀ A ⊆ ball x r, MeasurableSet A →
      μ (slopeImage (ball x r) u A) = ∫⁻ z in A, ENNReal.ofReal (ρ z) ∂μ) →
    ∀ z ∈ ball x r, ContDiffAt ℝ 2 u z

theorem strict_interior_det (μ : Measure E) [μ.IsAddHaarMeasure]
    (reg : StrictInteriorTwo μ) {u ρ : E → ℝ} (hs : StrictConvexOn ℝ univ u)
    (hm : ∀ {S : Set E}, IsOpen S → ∀ A ⊆ S, MeasurableSet A →
      μ (slopeImage S u A) = ∫⁻ z in A, ENNReal.ofReal (ρ z) ∂μ)
    {x : E} (hp : 0 < ρ x) (hf : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 ρ z) :
    ContDiffAt ℝ 2 u x ∧ |(fderiv ℝ (gradient u) x).det| = ρ x := by
  have hc := hf.self_of_nhds.continuousAt
  obtain ⟨r,hr,hrb⟩ := Metric.eventually_nhds_iff.mp
    (hf.and ((hc.eventually (Ioi_mem_nhds (show ρ x / 2 < ρ x by linarith))).and
      (hc.eventually (Iio_mem_nhds (show ρ x < 2 * ρ x by linarith)))))
  have hs' := hs.subset (subset_univ (ball x r)) (convex_ball x r)
  have hd := reg x r hr u ρ hs' (fun z hz => (hrb hz).1)
    ⟨ρ x / 2,2 * ρ x,by positivity,fun z hz => ⟨(hrb hz).2.1.le,(hrb hz).2.2.le⟩⟩ (hm isOpen_ball)
  exact ⟨hd x (mem_ball_self hr), hessian_abs_det_of_density μ isOpen_ball hs'.convexOn hd
    (hm isOpen_ball) (mem_ball_self hr) hc hp⟩
end
end P21481
