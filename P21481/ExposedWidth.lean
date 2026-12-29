import P21481.ExposedDensity
import P21481.LocalizedWidth

open Set Metric MeasureTheory
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {D : Set E} {u : E → ℝ}

/-- Combine the full measure bounds with the geometric output of
localization and the enclosing strip in John coordinates. -/
theorem shortest_axis_of_exposed_localization (ho : IsOpen D) (hc : ConvexOn ℝ D u)
    (hu : u 0 = 0) (hn : ∀ z ∈ D, 0 ≤ u z) (hma : ComparableMA μ D u)
    {R : ℝ} (hr : 0 < R) (hD : closedBall (0:E) R ⊆ D)
    (hloc : ∀ z ∈ closedBall (0:E) R, u z = 0 → z ≠ 0 →
      ∀ p, ExposesAt {x ∈ closedBall (0:E) R | u x ≤ 0} z p → z ∈ sphere 0 R)
    {d : ℝ} (hd : 0 < d) {l : ℝ → ℝ}
    (hstrip : ∀ t > 0, ∃ e : E, ‖e‖ = 1 ∧ ∃ b : ℝ,
      ∀ y ∈ sectionAt (closedBall (0:E) R) u t, |⟪y,e⟫ - b| ≤ d * l t) :
    Filter.Tendsto (fun t => l t / t) (nhdsWithin 0 (Ioi 0)) Filter.atTop := by
  let S := closedBall (0:E) R
  let Z := {x ∈ S | u x ≤ 0}
  have hcont := (hc.continuousOn ho).mono hD
  have hk : IsCompact Z := (isCompact_closedBall (0:E) R).of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic) inter_subset_left
  have hconv : Convex ℝ Z := (hc.subset hD (convex_closedBall _ _)).convex_le 0
  apply shortest_axis_of_localization ho hc hu hn hma hr hD _ hd hstrip
  have hsub : Z.extremePoints ℝ ⊆ {(0:E)} ∪ sphere 0 R := by
    apply extreme_of_exposed_closed hk hconv (isClosed_singleton.union isClosed_sphere)
    intro z hz' p hp
    by_cases he : z = 0
    · exact Or.inl he
    exact Or.inr (hloc z hz'.1 (le_antisymm hz'.2 (hn z (hD hz'.1))) he p hp)
  intro z hz' he
  exact (hsub hz').resolve_left he
end P21481
