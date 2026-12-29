import P21481.SectionBlowup
import P21481.AxisCounts
open Set Metric MeasureTheory
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {d : ℕ} [NeZero d]

/-- Apply both quantitative estimates to the very same sequence. -/
theorem local_of_axis_estimates (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (small : ∀ (D : Set E) (u : E → ℝ), IsOpen D → ConvexOn ℝ D u →
      u 0 = 0 → (∀ z ∈ D, 0 ≤ u z) → ComparableMA μ D u →
      ∀ q : SectionBlowup u d, closedBall (0:E) q.R ⊆ D →
      ∃ a > (0:ℝ), ∀ l : ℝ, 0 < l → l < 1 → a*l^(2*(d-q.k)) ≤ l^(d-1))
    (large : ∀ (D : Set E) (u : E → ℝ), IsOpen D → ConvexOn ℝ D u →
      u 0 = 0 → (∀ z ∈ D, 0 ≤ u z) → ComparableMA μ D u →
      ∀ q : SectionBlowup u d, closedBall (0:E) q.R ⊆ D →
      ∃ C v₀ : ℝ, ∀ v : ℝ, v₀ ≤ v → 1 ≤ v →
        v ≤ C * v ^ ((2*(q.k-1) : ℕ) / ((d:ℝ)+1))) :
    LocalRegularity μ d := by
  apply local_of_section_estimate μ hd he
  intro D u ho _ hc hu hn hma
  by_contra hf
  obtain ⟨q,hq⟩ := section_blowup ho hc hu hn hma he hf
  obtain ⟨a,ha,hsmall⟩ := small D u ho hc hu hn hma q hq
  obtain ⟨C,v₀,hlarge⟩ := large D u ho hc hu hn hma q hq
  exact incompatible_axis_bounds q.rankPos (Nat.add_sub_of_le q.rankLt.le) ha hsmall hlarge
end P21481
