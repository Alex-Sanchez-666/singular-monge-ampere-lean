import P21481.Inverse
import P21481.Conjugate
import P21481.RankUnique
import P21481.Comparison
open MeasureTheory Metric Set
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The radial source restricted to the open unit ball. -/
noncomputable def rankLaw (μ : Measure E) : Measure E :=
  (singularRadialMeasure μ).restrict (ball (0:E) 1)

variable {μ : Measure E} [μ.IsAddHaarMeasure] {Q : E → E} {u : E → ℝ}

theorem rankLaw_probability [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure] :
    IsProbabilityMeasure (rankLaw μ) := by
  constructor
  rw [rankLaw, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    singularRadialMeasure_ball μ zero_lt_one, ENNReal.ofReal_one]

theorem transport_rank_ae (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hQ : Measurable Q) (hac : (rankLaw μ).map Q ≪ μ)
    (hsel : ∀ᵐ x ∂rankLaw μ, Q x ∈ slopes (ball 0 1) u x) :
    ∀ᵐ x ∂rankLaw μ, x ∈ ball (0:E) 1 ∧ Q x ∈ slopes (ball 0 1) u x ∧
      ∀ z ∈ ball (0:E) 1, Q x ∈ slopes (ball 0 1) u z → z = x := by
  have h := ae_unique_rank μ hac (dualBall_lipschitz hc) (u:=u)
    (fun _ hx _ hy => dualBall_slope hc hx hy)
  have hb : ∀ᵐ x ∂rankLaw μ, x ∈ ball (0:E) 1 := ae_restrict_mem measurableSet_ball
  filter_upwards [hb, hsel, ae_of_ae_map hQ.aemeasurable h] with x hx hy hz
  exact ⟨hx,hy,hz x hx hy⟩

/-- Equation (inverse) for every Borel rank event. -/
theorem transport_inverse (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hQ : Measurable Q) (hac : (rankLaw μ).map Q ≪ μ)
    (hsel : ∀ᵐ x ∂rankLaw μ, Q x ∈ slopes (ball 0 1) u x)
    {A : Set E} (hA : MeasurableSet A) (hsub : A ⊆ ball (0:E) 1) :
    (rankLaw μ).map Q (slopeImage (ball 0 1) u A) = singularRadialMeasure μ A := by
  have h := (relationImage_inverse_and_cond hQ hA hsub
    (transport_rank_ae hc hQ hac hsel)).1
  exact h.trans ((Measure.restrict_apply hA).trans (congrArg _ (inter_eq_self_of_subset_left hsub)))

theorem transport_conditional (hc : ConvexOn ℝ (ball (0:E) 1) u)
    (hQ : Measurable Q) (hac : (rankLaw μ).map Q ≪ μ)
    (hsel : ∀ᵐ x ∂rankLaw μ, Q x ∈ slopes (ball 0 1) u x)
    {a : ℝ} (ha : a < 1) :
    (ProbabilityTheory.cond (rankLaw μ) (closedBall (0:E) a)).map Q =
      ProbabilityTheory.cond ((rankLaw μ).map Q)
        (slopeRegion (slopes (ball 0 1) u) a) :=
  (slopeRegion_inverse_and_cond hQ ha (transport_rank_ae hc hQ hac hsel)).2.2
end P21481
