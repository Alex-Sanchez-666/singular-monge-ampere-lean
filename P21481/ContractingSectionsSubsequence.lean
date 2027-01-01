import P21481.ExpandingConvexSubsequence
import P21481.DyadicSectionBall
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace


/-- The functions are extended continuously outside their domains.
Convexity and section contraction are used only on the original domains. -/
theorem contracting_sections_subsequence (F : ℕ → E → ℝ) (D : ℕ → Set E)
    (H : ℕ → ℝ) (hH : Tendsto H atTop atTop)
    (hcont : ∀ i, Continuous (F i)) (hn : ∀ i x, 0 ≤ F i x)
    (hv : ∀ i, ConvexOn ℝ (D i) (F i)) {a b : ℝ} (ha : 0 < a) (hb : 1 < b)
    (hi : ∀ i, ∀ x ∈ ball (0:E) a, x ∈ D i ∧ F i x ≤ 1)
    (hc : ∀ i, ∀ h : ℝ, 0 < h → h ≤ H i → ∀ x ∈ D i, F i x ≤ h/2 →
      b • x ∈ D i ∧ F i (b • x) ≤ h) :
    (∀ R : ℝ, ∀ᶠ i in atTop, ball (0:E) R ⊆ D i) ∧
    ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ U : E → ℝ,
      TendstoLocallyUniformly (F ∘ φ) U atTop ∧ ConvexOn ℝ univ U ∧ ∀ x, 0 ≤ U x := by
  have h (R : ℝ) : ∃ M > (0:ℝ), ∀ᶠ i in atTop,
      ∀ x ∈ ball (0:E) R, x ∈ D i ∧ F i x ≤ M := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (R/a) hb
    have hR : R < a*b^j := by rw [mul_comm]; exact (div_lt_iff₀ ha).mp hj
    refine ⟨2^j,by positivity,?_⟩
    filter_upwards [hH.eventually (eventually_ge_atTop ((2:ℝ)^j))] with i hle
    intro x hx
    exact dyadic_section_ball hb (hi i) (hc i) j hle x (ball_subset_ball hR.le hx)
  constructor
  · intro R
    obtain ⟨_,_,hu⟩ := h R
    exact hu.mono (fun _ h _ hx => (h _ hx).1)
  apply expanding_convex_subsequence F hcont hn
  intro R
  obtain ⟨M,hm,hu⟩ := h R
  refine ⟨M,hm,?_⟩
  filter_upwards [hu] with i h
  exact ⟨(hv i).subset (fun x hx => (h x hx).1) (convex_ball _ _),fun x hx => (h x hx).2⟩

end P21481
