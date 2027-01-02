import P21481.MedianRates
import P21481.RankPotentialLaw
open MeasureTheory Metric Set Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [Nontrivial E] {d : ℕ} [NeZero d] {X : Set E} {p : E → ℝ}

theorem median_scale_local_density_from_law (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (P : Measure E) [IsProbabilityMeasure P]
    (hlaw : P = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    {O : Set E} (hO : IsOpen O) (hK : slopes (ball 0 1) (rankPotential μ P) 0 ⊆ O)
    {c C : ℝ} (hc0 : 0 < c) (hcC : c ≤ C)
    (hb : ∀ᵐ y ∂μ, y ∈ O → c ≤ p y ∧ p y ≤ C) :
    ComparableMA μ (ball 0 1) (rankPotential μ P) ∧ MedianScale (rankPotential μ P) d := by
  obtain ⟨hc,_,heq⟩ := rankPotential_spec μ P
  exact median_scale_local_density hd he hc (heq.trans hlaw) hO hK hc0 hcC hb

theorem median_scale_convex_support_from_law (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (P : Measure E) [IsProbabilityMeasure P]
    (hlaw : P = μ.withDensity (fun y => ENNReal.ofReal (p y)))
    (hX : Convex ℝ X) (hfull : ∀ᵐ y ∂P, y ∈ X)
    (hb : ∀ M : ℝ, 0 < M → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ᵐ y ∂μ, y ∈ X ∩ ball 0 M → c ≤ p y ∧ p y ≤ C) :
    ComparableMA μ (ball 0 1) (rankPotential μ P) ∧ MedianScale (rankPotential μ P) d ∧
      gradient (rankPotential μ P) 0 ∈ closure X ∧
      slopes (ball 0 1) (rankPotential μ P) 0 = {gradient (rankPotential μ P) 0} ∧
      ∀ x ∈ ball (0:E) 1, x ∈ outerNormals X (gradient (rankPotential μ P) 0) →
        gradient (rankPotential μ P) 0 ∈ slopes (ball 0 1) (rankPotential μ P) x := by
  obtain ⟨hc,_,heq⟩ := rankPotential_spec μ P
  exact median_scale_convex_support hd he hc (heq.trans hlaw) hX (by rw [heq]; exact hfull) hb

end P21481
