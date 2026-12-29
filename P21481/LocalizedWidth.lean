import P21481.PolarInterior

open Set Metric MeasureTheory
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {D : Set E} {u : E → ℝ}

/-- Combine the full measure bounds with the geometric output of
localization and the enclosing strip in John coordinates. -/
theorem shortest_axis_of_localization (ho : IsOpen D) (hc : ConvexOn ℝ D u)
    (hu : u 0 = 0) (hn : ∀ z ∈ D, 0 ≤ u z) (hma : ComparableMA μ D u)
    {R : ℝ} (hr : 0 < R) (hD : closedBall (0:E) R ⊆ D)
    (hloc : ∀ z ∈ ({x ∈ closedBall (0:E) R | u x ≤ 0}).extremePoints ℝ,
      z ≠ 0 → z ∈ sphere 0 R)
    {d : ℝ} (hd : 0 < d) {l : ℝ → ℝ}
    (hstrip : ∀ t > 0, ∃ e : E, ‖e‖ = 1 ∧ ∃ b : ℝ,
      ∀ y ∈ sectionAt (closedBall (0:E) R) u t, |⟪y,e⟫ - b| ≤ d * l t) :
    Filter.Tendsto (fun t => l t / t) (nhdsWithin 0 (Ioi 0)) Filter.atTop := by
  let S := closedBall (0:E) R
  let Z := {x ∈ S | u x ≤ 0}
  have hz : (0:E) ∈ S := mem_closedBall_self hr.le
  have hcont := (hc.continuousOn ho).mono hD
  have hk : IsCompact Z := (isCompact_closedBall (0:E) R).of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic) inter_subset_left
  have hconv : Convex ℝ Z := (hc.subset hD (convex_closedBall _ _)).convex_le 0
  have he := zero_extreme ho (hD hz) hc hu hn hma hD hz
  obtain ⟨v,r,hp,hpolar⟩ := polar_interior_of_extreme_sphere hk hconv he hr hloc
  exact shortest_axis_growth (isCompact_closedBall _ _) hcont
    (fun z hz' => hn z (hD hz')) hp (v:=v)
    (fun y hy z hz' h => hpolar y hy z ⟨hz',h.le⟩) hd hstrip

end P21481
