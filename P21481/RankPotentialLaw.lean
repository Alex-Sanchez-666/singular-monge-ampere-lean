import P21481.RankTransportExistence
import P21481.GradientRegions
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

variable (μ : Measure E) [μ.IsAddHaarMeasure] (P : Measure E) [IsProbabilityMeasure P]

/-- The normalized potential of a law. Only its restriction to the open
ball is intrinsic, as proved in rank_transport_exists_unique. -/
noncomputable def rankPotential : E → ℝ := (rank_transport_exists μ P).choose

theorem rankPotential_spec :
    ConvexOn ℝ (ball (0:E) 1) (rankPotential μ P) ∧ rankPotential μ P 0 = 0 ∧
      (rankLaw μ).map (gradient (rankPotential μ P)) = P :=
  (rank_transport_exists μ P).choose_spec

theorem rankPotential_inverse (hac : P ≪ μ) :
    let u := rankPotential μ P
    (∀ᵐ x ∂rankLaw μ, gradient (dualBall u) (gradient u x) = x) ∧
    (∀ᵐ y ∂P, gradient u (gradient (dualBall u) y) = y) ∧
    P.map (gradient (dualBall u)) = rankLaw μ := by
  obtain ⟨hc,_,he⟩ := rankPotential_spec μ P
  have hb : (rankLaw μ).map (gradient (rankPotential μ P)) ≪ μ := by rw [he]; exact hac
  obtain ⟨h1,h2⟩ := gradients_inverse_ae hc hb
  have h3 := inverse_gradient_law hc hb
  rw [he] at h2 h3
  exact ⟨h1,h2,h3⟩

theorem rankPotential_region_inverse (hac : P ≪ μ)
    {A : Set E} (hA : MeasurableSet A) (hsub : A ⊆ ball (0:E) 1) :
    P (slopeImage (ball 0 1) (rankPotential μ P) A) = rankLaw μ A :=
  gradient_region_inverse (rankPotential_spec μ P).1 (rankPotential_spec μ P).2.2 hac hA hsub

theorem rankPotential_region_law (hac : P ≪ μ) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    let u := rankPotential μ P
    let S := slopeRegion (slopes (ball 0 1) u) a
    P S = ENNReal.ofReal a ∧
    P.restrict S = ((rankLaw μ).restrict (closedBall (0:E) a)).map (gradient u) ∧
    (ProbabilityTheory.cond (rankLaw μ) (closedBall (0:E) a)).map (gradient u) =
      ProbabilityTheory.cond P S :=
  gradient_region_law (rankPotential_spec μ P).1 (rankPotential_spec μ P).2.2 hac ha ha'

theorem rankPotential_median_null (hac : P ≪ μ) :
    P (slopes (ball 0 1) (rankPotential μ P) 0) = 0 :=
  median_null (rankPotential_spec μ P).1 (rankPotential_spec μ P).2.2 hac

end P21481
