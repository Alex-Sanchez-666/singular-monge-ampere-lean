import P21481.SectionChartAtMinimum
import P21481.SectionNormalization
import P21481.SectionChartHolder
import P21481.SectionUniformVolume
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem section_centered_normalization (ha : 0 < a) (b : ℝ) :
    ∃ δ > (0:ℝ), ∀ (D : Set E) (u f : E → ℝ), IsOpen D → Bornology.IsBounded D →
      ZeroBoundaryConvex D u → (∀ y ∈ D, a ≤ f y ∧ f y ≤ b) →
      (∀ A ⊆ D, MeasurableSet A →
        μ (slopeImage D u A) = ∫⁻ y in A, ENNReal.ofReal (f y) ∂μ) →
      ∀ x ∈ D, (∀ y ∈ D, u x ≤ u y) →
      ∃ L : E ≃ₗ[ℝ] E,
        let T := cutChart L (-L x)
        let d := (Module.finrank ℝ E:ℝ)
        let V := fun y => volumeFactor L ^ (2/d) * u (T.symm y)
        let S := T '' D
        IsOpen S ∧ ball (0:E) δ ⊆ S ∧ S ⊆ ball 0 (2*d+1) ∧
        (∀ y ∈ S, V 0 ≤ V y) ∧ V 0 ≤ 0 ∧ ZeroBoundaryConvex S V ∧
        (∀ y ∈ S, a ≤ f (T.symm y) ∧ f (T.symm y) ≤ b) ∧
        ∀ A ⊆ S, MeasurableSet A →
          μ (slopeImage S V A) = ∫⁻ y in A, ENNReal.ofReal (f (T.symm y)) ∂μ := by
  obtain ⟨m,_,δ,hm,_,hδ,hn⟩ := section_normalization μ ha b
  refine ⟨δ,hδ,?_⟩
  intro U v g ho hd hu hf he w hw hmin
  obtain ⟨L,c,_,_,hout,hball,hl,_⟩ := hn U v g ho hd hu hf he w hw hmin
  obtain ⟨hz,hi,hs⟩ := section_chart_at_minimum L c hw hball hout
  refine ⟨L,?_⟩
  intro T d V S
  have ht : 0 < volumeFactor L ^ (2/d) := by have := volumeFactor_pos L; positivity
  have h0 : T.symm 0 = w := T.symm_apply_eq.mpr hz.symm
  refine ⟨T.isOpenMap U ho,hi,hs,?_,?_,section_chart_trace L _ hu ht,?_,
    section_chart_density μ L _ he⟩
  · rintro _ ⟨y,hy,rfl⟩
    unfold V
    rw [h0,T.symm_apply_apply]
    exact mul_le_mul_of_nonneg_left (hmin y hy) ht.le
  · unfold V
    rw [h0]
    rw [mul_neg] at hl
    exact neg_nonneg.mp (hm.le.trans hl)
  rintro _ ⟨y,hy,rfl⟩
  simpa using hf y hy
end P21481
