import P21481.CutoffTestLimits
import P21481.SectionInverseMass
open TopologicalSpace
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem cutoff_of_inverse_limits [FiniteDimensional ℝ E] (u : ℕ → E → ℝ)
    (hn : ∀ i z, 0 ≤ u i z) (h0 : ∀ i, u i 0 = 0)
    {C : ℝ} (hb : ∀ i, sectionAt univ (u i) 1 ⊆ closedBall (0:E) C)
    (A : ℕ → ℝ → NonemptyCompacts E) (B : ℝ → NonemptyCompacts E)
    (ha : ∀ i t, 0 < t → (A i t : Set E) = sectionAt univ (u i) t)
    (hA : ∀ t, 0 < t → Tendsto (fun i => A i t) atTop (𝓝 (B t)))
    {W : Submodule ℝ E} {ρ α : Measure E} (h : AngularRepresentation W ρ α)
    (μ : Measure E) [μ.IsAddHaarMeasure] {G : E → E} (hg : Measurable G)
    {v : ℝ} (hv : 0 < v) (ht : Tendsto B (𝓝[>] v) (𝓝 (B v)))
    (hc : ∀ i, ConvexOn ℝ univ (u i))
    (σ : ℕ → Measure E) (hs : CompactTestLimit σ ρ)
    (hσ : ∀ i S, MeasurableSet S → σ i S = μ (slopeImage univ (u i) S))
    (hlim : ∀ w > 0, CompactTestLimit
      (fun i => (μ.restrict (A i w : Set E)).map (gradient (entireDual (u i))))
      ((μ.restrict (B w : Set E)).map G)) :
    (∀ f : E → ℝ≥0∞, Measurable f →
      (∫⁻ y in (B v : Set E), f (G y) ∂μ) = cutIntegral α (supportRadius B v) f) ∧
    μ (B v : Set E) = (∫⁻ θ, supportRadius B v θ ∂α) ∧
    (∫⁻ θ, supportRadius B v θ ^ 2 ∂α) =
      (∫⁻ y in (B v : Set E), ENNReal.ofReal ‖G y‖ ∂μ) * 2 := by
  refine cutoff_of_test_limits u hn h0 hb A B ha hA h μ hg hv ht σ
    (fun w i => (μ.restrict (A i w : Set E)).map (gradient (entireDual (u i)))) hs hlim hσ ?_
  intro w hw i S hS
  rw [ha i w hw]
  exact section_inverse_mass μ (hc i) (h0 i) w S hS

end P21481
