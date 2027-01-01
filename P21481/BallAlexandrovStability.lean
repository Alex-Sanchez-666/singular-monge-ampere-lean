import P21481.AlexandrovWeakContinuity
import P21481.Restriction
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace InnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
open TopologicalSpace

variable [MeasurableSpace E] [BorelSpace E]

/-- Phase 1 literature input. Fixed-measure case of weak continuity of
Alexandrov measures on one open ball (Figalli, The Monge–Ampère Equation
and Its Applications, 2017, DOI 10.4171/170, cited in contact.tex).
Only the restrictions of the functions to this ball enter the statement. -/
def BallAlexandrovStability (μ : Measure E) : Prop :=
  ∀ (R : ℝ), 0 < R → ∀ (F : ℕ → E → ℝ) (u : E → ℝ) (ν : Measure E),
    (∀ i, ConvexOn ℝ (ball 0 R) (F i)) →
    ConvexOn ℝ (ball 0 R) u →
    TendstoLocallyUniformlyOn F u atTop (ball 0 R) →
    (∀ i A, MeasurableSet A → A ⊆ ball (0:E) R →
      ν A = μ (slopeImage (ball 0 R) (F i) A)) →
    ∀ A, MeasurableSet A → A ⊆ ball (0:E) R →
      ν A = μ (slopeImage (ball 0 R) u A)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem stable_mass_on_ball {μ ν : Measure E} (hw : BallAlexandrovStability μ)
    {F : ℕ → E → ℝ} {u : E → ℝ} {D : ℕ → Set E}
    (hc : ∀ i, ConvexOn ℝ (D i) (F i)) (hu : ConvexOn ℝ univ u)
    (ht : TendstoLocallyUniformly F u atTop)
    (hm : ∀ i A, MeasurableSet A → A ⊆ interior (D i) →
      ν A = μ (slopeImage (D i) (F i) A))
    {R : ℝ} (hr : 0 < R) (hd : ∀ᶠ i in atTop, ball (0:E) R ⊆ D i) :
    ∀ A, MeasurableSet A → A ⊆ ball (0:E) R →
      ν A = μ (slopeImage (ball 0 R) u A) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hd
  have hs (i : ℕ) := hN (N+i) (Nat.le_add_right _ _)
  apply hw R hr (fun i => F (N+i)) u ν
    (fun i => (hc _).subset (hs i) (convex_ball _ _))
    (hu.subset (subset_univ _) (convex_ball _ _))
  · suffices h : TendstoLocallyUniformly (fun i => F (N+i)) u atTop from
      h.tendstoLocallyUniformlyOn
    rw [Metric.tendstoLocallyUniformly_iff] at ht ⊢
    intro ε hε x
    obtain ⟨s,hx,h⟩ := ht ε hε x
    obtain ⟨k,hk⟩ := eventually_atTop.1 h
    exact ⟨s,hx,eventually_atTop.2 ⟨k,fun i hi => hk (N+i) (by omega)⟩⟩
  intro i A ha hA
  have h : A ⊆ interior (ball (0:E) R) := by rwa [isOpen_ball.interior_eq]
  rw [slopeImage_restrict (hc _) (hs i) h]
  exact hm _ _ ha (h.trans (interior_mono (hs i)))

end P21481
