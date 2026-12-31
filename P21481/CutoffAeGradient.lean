import P21481.CutoffInverseLimits
import P21481.MovingSectionMoment
import P21481.MovingSectionTestLimit
open TopologicalSpace
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem cutoff_of_ae_gradient_limit [FiniteDimensional ℝ E] (u : ℕ → E → ℝ)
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
    (hlim : ∀ w > 0, ∀ᵐ y ∂μ, y ∈ interior (B w : Set E) →
      Tendsto (fun i => gradient (entireDual (u i)) y) atTop (𝓝 (G y)))
    {M : ℝ≥0∞} (hm : ∀ i,
      (∫⁻ y in (A i v : Set E), ENNReal.ofReal ‖gradient (entireDual (u i)) y‖ ∂μ) ≤ M) :
    (∀ f : E → ℝ≥0∞, Measurable f →
      (∫⁻ y in (B v : Set E), f (G y) ∂μ) = cutIntegral α (supportRadius B v) f) ∧
    μ (B v : Set E) = (∫⁻ θ, supportRadius B v θ ∂α) ∧
    (∫⁻ θ, supportRadius B v θ ^ 2 ∂α) ≤ M * 2 := by
  have hconv (w : ℝ) (hw : 0 < w) (i : ℕ) : Convex ℝ (A i w : Set E) := by
    rw [ha i w hw]
    exact sectionAt_convex _ _ _
  have hsub (w : ℝ) (hw : 0 < w) (i : ℕ) :
      (A i w : Set E) ⊆ closedBall (0:E) (max 1 w * C) := by
    rw [ha i w hw]
    exact section_height_bound (fun z _ => hn i z) (hb i) hw
  have htst (w : ℝ) (hw : 0 < w) := moving_section_test_limit μ (hA w hw) (hconv w hw)
    (isCompact_closedBall _ _) (hsub w hw)
    (fun i => gradient_measurable (entireDual (u i))) hg (hlim w hw)
  obtain ⟨hi,hvol,he⟩ := cutoff_of_inverse_limits u hn h0 hb A B ha hA h μ hg hv ht hc σ hs hσ htst
  refine ⟨hi,hvol,he.trans_le ?_⟩
  exact mul_le_mul_of_nonneg_right (moving_section_moment_le μ (hA v hv) (hconv v hv)
    (fun i => gradient_measurable (entireDual (u i))) (hlim v hv) hm) (by norm_num)

end P21481
