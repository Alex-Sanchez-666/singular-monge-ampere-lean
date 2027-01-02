import P21481.SectionQuotientPair
import P21481.SectionNormalizedRate
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem section_summable_quotients (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (hR : 0 < R) :
    ∃ θ δ ρ m M : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < δ ∧ 0 < ρ ∧ 0 < m ∧ 0 < M ∧
    ∀ H : ℝ, 0 ≤ H → ∃ N : ℕ, ∃ e : ℕ → ℝ, Summable e ∧
    (∀ B : ℝ, Summable (fun i => e i + 2*B*sectionStep ρ i)) ∧
    ∀ (z : E) (D : Set E) (u f : E → ℝ), IsOpen D → ball z s ⊆ D → D ⊆ ball z R →
      ZeroBoundaryConvex D u → (∀ y ∈ D, a ≤ f y ∧ f y ≤ b) →
      (∀ A ⊆ D, MeasurableSet A →
        μ (slopeImage D u A) = ∫⁻ y in A, ENNReal.ofReal (f y) ∂μ) →
      (∀ y ∈ D, ∀ x ∈ D, |f y - f x| ≤ H * Real.sqrt ‖y-x‖) →
      ∀ x ∈ ball z (s/2), ∀ p ∈ slopes D u x, ∀ h : ℝ, 0 < h → h ≤ δ →
        ∃ w : ℕ → E → ℝ, ∀ i : ℕ, N ≤ i →
          SectionQuotientPair μ x (interiorCut D u x p (h * θ^i))
            (interiorCut D u x p (h * θ^(i+1))) (w i) (w (i+1)) (f x)
            (h * θ^i) ρ m M (sectionStep ρ i) (e i) := by
  obtain ⟨θ,δ,ρ,m,M,hθ,hθ',hδ,hρ,hm,hM,hseq⟩ := section_normalized_rate μ ha hb hs hR
  refine ⟨θ,δ,ρ,m,M,hθ,hθ',hδ,hρ,hm,hM,?_⟩
  intro H hH
  obtain ⟨N,C,_,hN⟩ := hseq H hH
  have he := section_quotient_summable C ρ
  refine ⟨N,_,he,fun B => he.add ((section_step_summable ρ).mul_left (2*B)),?_⟩
  intro z D u f ho hi hout hu hf hmass hmod x hx p hp h hh hh'
  obtain ⟨w,hw⟩ := hN z D u f ho hi hout hu hf hmass hmod x hx p hp h hh hh'
  exact ⟨w,fun i hi => section_to_quotient_pair μ (section_step_inside hρ i).1
    (section_step_inside hρ i).2 (hw i hi)⟩
end P21481
