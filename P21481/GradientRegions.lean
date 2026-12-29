import P21481.GradientTransport
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem gradient_region_inverse (hc : ConvexOn ℝ (ball (0:E) 1) u)
    {P : Measure E} (hlaw : (rankLaw μ).map (gradient u) = P) (hac : P ≪ μ)
    {A : Set E} (hA : MeasurableSet A) (hsub : A ⊆ ball (0:E) 1) :
    P (slopeImage (ball 0 1) u A) = rankLaw μ A := by
  subst P
  rw [transport_inverse hc (gradient_measurable u) hac (gradient_selection μ hc) hA hsub]
  rw [rankLaw,Measure.restrict_apply hA,inter_eq_self_of_subset_left hsub]

theorem gradient_region_law [Nontrivial E] (hc : ConvexOn ℝ (ball (0:E) 1) u)
    {P : Measure E} (hlaw : (rankLaw μ).map (gradient u) = P) (hac : P ≪ μ)
    {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    let S := slopeRegion (slopes (ball 0 1) u) a
    P S = ENNReal.ofReal a ∧
    P.restrict S = ((rankLaw μ).restrict (closedBall (0:E) a)).map (gradient u) ∧
    (ProbabilityTheory.cond (rankLaw μ) (closedBall (0:E) a)).map (gradient u) =
      ProbabilityTheory.cond P S := by
  subst P
  have hQ := gradient_measurable u
  obtain ⟨h1,h2,h3⟩ := slopeRegion_inverse_and_cond hQ ha'
    (transport_rank_ae hc hQ hac (gradient_selection μ hc))
  refine ⟨h1.trans ?_,h2,h3⟩
  rw [rankLaw,Measure.restrict_apply measurableSet_closedBall,
    inter_eq_self_of_subset_left (closedBall_subset_ball ha'),singularRadialMeasure_closedBall μ ha]

theorem median_null [Nontrivial E] (hc : ConvexOn ℝ (ball (0:E) 1) u)
    {P : Measure E} (hlaw : (rankLaw μ).map (gradient u) = P) (hac : P ≪ μ) :
    P (slopes (ball 0 1) u 0) = 0 := by
  have h := gradient_region_inverse hc hlaw hac (measurableSet_singleton (0:E))
    (singleton_subset_iff.mpr (mem_ball_self one_pos))
  have hs : slopeImage (ball 0 1) u {(0:E)} = slopes (ball 0 1) u 0 := by
    ext x
    simp [slopeImage]
  rw [← hs,h,rankLaw,Measure.restrict_apply (measurableSet_singleton _),
    inter_eq_self_of_subset_left (singleton_subset_iff.mpr (mem_ball_self one_pos))]
  have hν : singularRadialMeasure μ ≪ μ := withDensity_absolutelyContinuous _ _
  exact hν (measure_singleton _)
end P21481
