import P21481.Tilt
import P21481.ExposedTest

open Set Metric
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- Choose the intercept on the sphere once. For each smaller target
width η, a sufficiently small tilt confines the section to the desired
half-space and bounds its depth by twice the depth at the exposed point. -/
theorem exposed_tilt {e p : E} {R : ℝ} (hr : 0 < R) {v : E → ℝ}
    (hc : ContinuousOn v (closedBall e R)) (hn : ∀ z ∈ closedBall e R, 0 ≤ v z)
    (he : v e = 0) (hex : ExposesAt {z ∈ closedBall e R | v z = 0} e p) :
    ∃ δ > 0, ∀ η > (0:ℝ), ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀,
      let w := fun z => v z - ε * (⟪p,z-e⟫ + δ)
      w e = -(ε*δ) ∧ (∀ z ∈ sphere e R, 0 < w z) ∧
      ∀ z ∈ closedBall e R, w z < 0 → ⟪p,z-e⟫ < η ∧ -2*(ε*δ) ≤ w z := by
  let ℓ := fun z => ⟪p,z-e⟫
  have hl : Continuous ℓ := continuous_const.inner (continuous_id.sub continuous_const)
  have hs : sphere e R ⊆ closedBall e R := sphere_subset_closedBall
  have hstrict : ∀ z ∈ sphere e R, v z = 0 → ℓ z < 0 := by
    intro z hz hv
    apply hex z ⟨hs hz,hv⟩
    rintro rfl
    exact hr.ne (by simpa using mem_sphere.mp hz)
  obtain ⟨δ,hδ,hpos⟩ := tilt_positive_on_compact (isCompact_sphere e R) (hc.mono hs)
    hl.continuousOn (fun z hz => hn z (hs hz)) hstrict
  refine ⟨δ,hδ,?_⟩
  intro η hη
  have hzero : ∀ z ∈ closedBall e R, v z = 0 → ℓ z ≤ 0 := by
    intro z hz hv
    by_cases h : z = e
    · simp [ℓ,h]
    exact (hex z ⟨hz,hv⟩ h).le
  obtain ⟨b,hb,H⟩ := tilted_sublevel_exposing_bound (isCompact_closedBall e R)
    hc hl.continuousOn hn hzero (lt_min hη hδ) δ
  refine ⟨min δ b, lt_min hδ hb, ?_⟩
  intro ε hε
  refine ⟨by simp [he],hpos ε ⟨hε.1,(le_min_iff.mp hε.2).1⟩,?_⟩
  intro z hz hw
  have hh := H ε ⟨hε.1,(le_min_iff.mp hε.2).2⟩ z hz hw
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hh
  refine ⟨h1,?_⟩
  change -2*(ε*δ) ≤ v z - ε * (ℓ z + δ)
  linarith [hn z hz,mul_lt_mul_of_pos_left h2 hε.1]
end P21481
