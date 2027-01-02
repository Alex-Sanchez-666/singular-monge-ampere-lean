import P21481.SectionSmallMass
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u ρ : E → ℝ} {D : Set E} {x z p : E} {r R : ℝ}

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {a b : ℝ}

theorem section_interior_gap (ha : 0 < a) (hr : 0 < r) :
    ∃ δ > (0:ℝ), ∀ (x : E) (D : Set E) (u ρ : E → ℝ),
      ball x (2*r) ⊆ D → ConvexOn ℝ D u → (∀ y ∈ D, u y ≤ 0) →
      (∀ y ∈ D, a ≤ ρ y) →
      μ (slopeImage D u (ball x r)) = (∫⁻ y in ball x r, ENNReal.ofReal (ρ y) ∂μ) →
      u x ≤ -δ := by
  obtain ⟨L,hL,hl⟩ := section_small_mass μ ha hr
  refine ⟨r*L/2,by positivity,?_⟩
  intro w S v f hi hc hn hf hm
  by_contra! hd
  have hsub : ball w r ⊆ S := (ball_subset_ball (by linarith : r ≤ 2*r)).trans hi
  have he : slopeImage S v (ball w r) ⊆ ball (0:E) L := by
    rintro q ⟨y,hy,hq⟩
    have hyS : closedBall y r ⊆ S := by
      intro t ht
      apply hi
      rw [mem_ball]
      linarith [dist_triangle t y w,mem_closedBall.mp ht,mem_ball.mp hy]
    apply mem_ball_zero_iff.mpr
    apply lt_of_mul_lt_mul_left _ hr.le
    linarith [section_slope_depth hn hr hyS hq,section_nearby_depth hc hn hsub hy]
  apply hl.not_ge
  calc
    _ = ENNReal.ofReal a * μ (ball w r) := by rw [μ.addHaar_ball_center w r]
    _ = ∫⁻ _ in ball w r, ENNReal.ofReal a ∂μ := by rw [setLIntegral_const]
    _ ≤ ∫⁻ t in ball w r, ENNReal.ofReal (f t) ∂μ :=
      setLIntegral_mono' measurableSet_ball (fun t ht => ENNReal.ofReal_le_ofReal (hf t (hsub ht)))
    _ = _ := hm.symm
    _ ≤ _ := measure_mono he
end P21481
