import P21481.QuantileSingleton
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {u : E → ℝ}
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {X : Set E} {p : E → ℝ}

theorem full_support_homeomorphism_proved {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (he : Module.finrank ℝ E = d) (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hlaw : (rankLaw μ).map (gradient u) = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ ball 0 M → c ≤ p y ∧ p y ≤ C)
    :
    MedianScale u d ∧ ∃ H : (ball (0:E) 1) ≃ₜ E,
      (∀ x, H x = gradient u x) ∧ (∀ y, (H.symm y : E) = gradient (dualBall u) y) := by
  have hf : ∀ᵐ y ∂(rankLaw μ).map (gradient u), y ∈ (univ : Set E) :=
    Eventually.of_forall fun _ => trivial
  have hb' : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ univ ∩ ball 0 M → c ≤ p y ∧ p y ≤ C := by simpa using hb

  have rock : ContactSum (univ : Set E) u := by
    intro y _ z hz
    refine ⟨z, ?_, 0, ?_, by simp⟩
    · simpa only [closure_univ] using hz
    · intro w _
      simp
  obtain ⟨_, _, _, hm, _⟩ :=
    median_scale_convex_support hd he hc hlaw convex_univ hf hb'
  apply full_support_homeomorphism hd he hc hlaw hb
  intro x hx _
  have hs := quantile_singleton hc hlaw isOpen_univ convex_univ hf hb' rock hm hx
  exact (singleton_at_point isOpen_ball hc hx hs).1
end P21481
