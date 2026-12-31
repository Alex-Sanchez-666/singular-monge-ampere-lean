import P21481.ReflectedHalfBall
import P21481.SlopeAtZeroFromComparison
import P21481.StrictSlopeOfProjectedMass
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]
open scoped ENNReal

/-- Lemma reflection. The exponent may be any positive real number.
In the projected equation it is the reciprocal of the codimension. -/
theorem cone_reflection (μ : Measure E) [μ.IsAddHaarMeasure]
    {O : Set E} (ho : IsOpen O) (hne : O.Nonempty)
    {G : E → ℝ} (hc : ConvexOn ℝ O G) (hfin : FiniteConjugate O G)
    (hs : ∀ t : ℝ, 0 < t → ∀ z ∈ closure O, t • z ∈ closure O)
    {w : E → ℝ≥0∞} {α : ℝ} (ha : 0 < α) (hm : Measurable w)
    (hw : ConcaveOn ℝ O (fun z => (w z).toReal ^ α)) (hf : ∀ z ∈ O, w z ≠ ∞)
    {d : ℝ≥0∞} (hd : 0 < d) (hd' : d ≠ ∞) :
    let F := openConjugate O G
    F 0 = 0 → (∀ x, 0 ≤ F x) → slopes univ F 0 = {0} →
    slopeImage univ F univ ⊆ closure O →
    (∀ A, MeasurableSet A → (∫⁻ z in slopeImage univ F A ∩ O, w z ∂μ) =
        d * singularRadialMeasure μ A) → O = univ := by
  intro F h0 hn hz hi hmass
  by_contra hp
  obtain ⟨e,he,hen,hdual⟩ := cone_dual_unit ho hc.1 hne hs hp
  have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [hen]; exact one_ne_zero)
  let _ : Nontrivial E := ⟨e,0,he0⟩
  have hF : ConvexOn ℝ univ F := open_conjugate_convex hfin hne
  have hpos := strict_slope_of_projected_mass μ ho hc hfin he hen hdual hs ha hm hw hf
    hd hd' hz hi hmass
  obtain ⟨c,hc',hgap⟩ := hemisphere_reflection_gap hF hen
    (fun x p h => hdual p (hi ⟨x,mem_univ _,h⟩)) hpos
  obtain ⟨S,hS⟩ := normal_reflection hen
  obtain ⟨M,hM⟩ := reflected_half_ball μ ho hc.1 hs ha hm hw hf hd hd' hF hmass he hen hS
    (c:=c) (fun x hx ht => by rw [hS]; exact hgap x hx ht)
  have hsl := slope_at_zero_from_comparison hF h0 hn hc' S M hM
  rw [hz,mem_singleton_iff] at hsl
  exact smul_ne_zero hc'.ne' he0 hsl

end P21481
