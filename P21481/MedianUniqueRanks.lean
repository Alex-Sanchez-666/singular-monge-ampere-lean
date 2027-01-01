import P21481.AeDiffConvexInterior
import P21481.OpenConjugate
import P21481.RankUnique
import P21481.MedianCompactImage
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal Pointwise RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K A : Set E} {u : E → ℝ}

theorem compact_unique_ranks [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] (hc : ConvexOn ℝ univ u) (hk : IsCompact K)
    (ha : IsCompact A) (hs : A ⊆ K) {r : ℝ≥0∞} (hr : r < μ (slopeImage univ u A)) :
    ∃ L : Set E, IsCompact L ∧ r < μ L ∧ ∀ y ∈ L, ∀ x ∈ K, y ∈ slopes K u x → x ∈ A := by
  have hne : K.Nonempty := by
    obtain ⟨_,x,hx,_⟩ := nonempty_of_measure_ne_zero (ne_of_gt (bot_le.trans_lt hr))
    exact ⟨x,hs hx⟩
  have hf : FiniteConjugate K u := by
    intro y
    have hcont : ContinuousOn (fun x => ⟪x,y⟫ - u x) K :=
      (continuousOn_id.inner continuousOn_const).sub
        ((hc.continuousOn isOpen_univ).mono (subset_univ _))
    obtain ⟨M,hM⟩ := (hk.image_of_continuousOn hcont).bddAbove
    refine ⟨M,?_⟩
    rintro _ ⟨x,rfl⟩
    exact hM ⟨x,x.property,rfl⟩
  have hd : ∀ᵐ y ∂μ, DifferentiableAt ℝ (openConjugate K u) y := by
    simpa using ae_diff_convex_interior μ (open_conjugate_convex hf hne)
  obtain ⟨N,hN,hm,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hd)
  have hl : r < μ (slopeImage univ u A \ N) := by
    rwa [measure_sdiff_null hz]
  obtain ⟨L,hsL,hL,hlt⟩ := ((compact_entire_slope_image ha hc).measurableSet.diff hm).exists_lt_isCompact hl
  refine ⟨L,hL,hlt,?_⟩
  intro y hy x hx hp
  obtain ⟨⟨z,hz',hp'⟩,hout⟩ := hsL hy
  have hd' : DifferentiableAt ℝ (openConjugate K u) y := by
    by_contra h
    exact hout (hN h)
  have he := slopes_unique_of_differentiable hd'
    (open_conjugate_pair hf hx hp).2
    (open_conjugate_pair hf (hs hz') (fun w _ => hp' w (mem_univ _))).2
  exact he ▸ hz'
end P21481
