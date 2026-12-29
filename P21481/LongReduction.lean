import P21481.Compression
import P21481.AxisReduction
open Set Metric MeasureTheory
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {d : ℕ} [NeZero d]


/-- Only the long-axis comparison remains in this reduction. -/
theorem local_of_long_axes (hd : 2 ≤ d) (he : Module.finrank ℝ E = d)
    (large : ∀ (D : Set E) (u : E → ℝ), IsOpen D → ConvexOn ℝ D u →
      u 0 = 0 → (∀ z ∈ D, 0 ≤ u z) → ComparableMA μ D u →
      ∀ q : SectionBlowup u d, closedBall (0:E) q.R ⊆ D →
      ∃ C v₀ : ℝ, ∀ v : ℝ, v₀ ≤ v → 1 ≤ v →
        v ≤ C * v ^ ((2*(q.k-1) : ℕ) / ((d:ℝ)+1))) :
    LocalRegularity μ d := by
  exact local_of_axis_estimates μ hd he
    (fun _ _ ho hc hu hn hma q hD => compression_estimate ho hc hu hn hma he q hD) large
end P21481
