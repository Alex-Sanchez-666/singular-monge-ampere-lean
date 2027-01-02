import P21481.ContrastPinched
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ}

/-- A measurable inverse pushes Haar measure on the range of the
subgradient relation to the Alexandrov measure, including at atoms. -/
theorem entire_mass_of_inverse (hc : ConvexOn ℝ univ f) {g : E → E}
    (hg : Measurable g) (hi : ∀ᵐ y ∂μ, ∀ x : E, y ∈ slopes univ f x → g y = x) :
    ∃ ν : Measure E, IsLocallyFiniteMeasure ν ∧
      ∀ A : Set E, MeasurableSet A → ν A = μ (slopeImage univ f A) := by
  let S := slopeImage univ f univ
  let ν := (μ.restrict S).map g
  have mass (A : Set E) (ha : MeasurableSet A) : ν A = μ (slopeImage univ f A) := by
    rw [show ν = (μ.restrict S).map g from rfl, Measure.map_apply hg ha,
      Measure.restrict_apply (hg ha)]
    apply measure_congr
    filter_upwards [hi] with y hy
    apply propext
    constructor
    · rintro ⟨h, x, _, hx⟩
      exact ⟨x, hy x hx ▸ (show g y ∈ A from h), hx⟩
    rintro ⟨x,ha',hx⟩
    exact ⟨show g y ∈ A by rwa [hy x hx], x,mem_univ x,hx⟩
  refine ⟨ν,?_,mass⟩
  constructor
  intro x
  refine ⟨closedBall x 1,closedBall_mem_nhds x one_pos,?_⟩
  rw [mass _ measurableSet_closedBall]
  exact (compact_entire_slope_image (isCompact_closedBall _ _) hc).measure_lt_top
end P21481
