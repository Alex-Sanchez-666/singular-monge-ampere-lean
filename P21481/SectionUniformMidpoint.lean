import P21481.SectionMidpointStable
import P21481.SectionStrictCompactness
import P21481.InteriorSectionReduction
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D A : Set E} {u f : E → ℝ} {x z p : E} {r s R a b : ℝ}

variable [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

theorem section_uniform_midpoint (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hs : r < s) (hR : 0 < R) : ∃ δ > (0:ℝ),
    ∀ (D : Set E) (u f : E → ℝ), IsOpen D → ball (0:E) s ⊆ D → D ⊆ ball 0 R →
      ZeroBoundaryConvex D u → (∀ y ∈ D, a ≤ f y ∧ f y ≤ b) →
      (∀ A ⊆ D, MeasurableSet A →
        μ (slopeImage D u A) = ∫⁻ y in A, ENNReal.ofReal (f y) ∂μ) →
      ∀ y ∈ sphere (0:E) r, δ ≤ u 0 + u y - 2*u ((1/2:ℝ) • y) := by
  by_contra! h
  obtain ⟨ε,_,hε,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose S v g ho hi he hu hf hm w hw hbad using fun i => h (ε i) (hε i)
  obtain ⟨φ,hφ,G,hG,hlim,_,hin,_,_,hc,_,_⟩ :=
    section_strict_compactness μ ha hb hR 0 S v g ho hi he hu hf hm
  have hk := (closedBall_subset_ball hs).trans hin
  have ht' := (section_limit_compact (S:=S ∘ φ) (v:=v ∘ φ) hG hlim
    (isCompact_closedBall 0 r) hk).2
  obtain ⟨δ,hδ,hl⟩ := section_midpoint_stable hr hk hc hG.neg.continuousOn ht'
  obtain ⟨i,hi',hsmall⟩ := (hl.and ((ht.comp hφ.tendsto_atTop).eventually (gt_mem_nhds hδ))).exists
  exact (hbad (φ i)).not_ge (hsmall.le.trans (hi' _ (hw (φ i))))
end P21481
