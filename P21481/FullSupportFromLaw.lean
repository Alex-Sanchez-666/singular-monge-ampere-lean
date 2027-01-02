import P21481.FullSupportClosed
import P21481.RankPotentialLaw
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {X : Set E} {p : E → ℝ}

theorem full_support_homeomorphism_from_law {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (he : Module.finrank ℝ E = d) (P : Measure E) [IsProbabilityMeasure P]
    (hlaw : P = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ ball 0 M → c ≤ p y ∧ p y ≤ C)
    :
    MedianScale (rankPotential μ P) d ∧ ∃ H : (ball (0:E) 1) ≃ₜ E,
      (∀ x, H x = gradient (rankPotential μ P) x) ∧ (∀ y, (H.symm y : E) = gradient (dualBall (rankPotential μ P)) y) := by
  obtain ⟨hc,_,heq⟩ := rankPotential_spec μ P
  exact full_support_homeomorphism_proved hd he hc (heq.trans hlaw) hb

end P21481
