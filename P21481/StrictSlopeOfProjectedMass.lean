import P21481.WeightedLocalization
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]
open scoped ENNReal

theorem strict_slope_of_projected_mass (μ : Measure E) [μ.IsAddHaarMeasure]
    {O : Set E} (ho : IsOpen O) {G : E → ℝ} (hc : ConvexOn ℝ O G)
    (hfin : FiniteConjugate O G)
    {e : E} (he : e ∈ O) (hen : ‖e‖ = 1) (hdual : ∀ z ∈ closure O, 0 ≤ ⟪e,z⟫)
    (hs : ∀ t : ℝ, 0 < t → ∀ z ∈ closure O, t • z ∈ closure O)
    {w : E → ℝ≥0∞} {α : ℝ} (ha : 0 < α) (hm : Measurable w)
    (hw : ConcaveOn ℝ O (fun z => (w z).toReal ^ α)) (hf : ∀ z ∈ O, w z ≠ ∞)
    {d : ℝ≥0∞} (hd : 0 < d) (hd' : d ≠ ∞) :
    let F := openConjugate O G
    slopes univ F 0 = {0} → slopeImage univ F univ ⊆ closure O →
    (∀ A, MeasurableSet A → (∫⁻ z in slopeImage univ F A ∩ O, w z ∂μ) =
        d * singularRadialMeasure μ A) →
    ∀ x : E, x ≠ 0 → 0 ≤ ⟪e,x⟫ → ∀ p ∈ slopes univ F x, 0 < ⟪e,p⟫ := by
  intro F h0 hi hmass
  exact strict_slope_of_localization ho hc hfin he hen hdual h0 hi
    (weighted_localization μ ho hc.1 hs ha hm hw hf hd hd'
      (open_conjugate_convex hfin ⟨e,he⟩) hi hmass)

end P21481
