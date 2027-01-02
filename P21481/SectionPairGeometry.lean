import P21481.SectionNestedBall
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]


theorem section_pair_geometry (ha : 0 < a) (b : ℝ) :
    ∃ m M δ : ℝ, 0 < m ∧ 0 < M ∧ 0 < δ ∧
    ∀ (D : Set E) (u f : E → ℝ) (x p : E) (h θ : ℝ), p ∈ slopes D u x →
      0 < h → 0 < θ → θ ≤ 1 →
      let S := interiorCut D u x p h
      let V := sectionTilt u p (u x - ⟪p,x⟫ + h)
      IsOpen S → Bornology.IsBounded S → x ∈ S → ZeroBoundaryConvex S V →
      (∀ y ∈ S, a ≤ f y ∧ f y ≤ b) →
      (∀ A ⊆ S, MeasurableSet A →
        μ (slopeImage S V A) = ∫⁻ y in A, ENNReal.ofReal (f y) ∂μ) →
      ∃ L : E ≃ₗ[ℝ] E,
        let T := cutChart L (-L x)
        let d := (Module.finrank ℝ E:ℝ)
        let t := volumeFactor L ^ (2/d)
        let U := T '' interiorCut D u x p (h*θ)
        T x = 0 ∧ ball (0:E) (θ*δ) ⊆ U ∧ U ⊆ T '' S ∧
        T '' S ⊆ ball 0 (2*d+1) ∧ m ≤ t*h ∧ t*h ≤ M := by
  obtain ⟨m,M,δ,hm,hM,hδ,hn⟩ := section_normalization μ ha b
  refine ⟨m,M,δ,hm,hM,hδ,?_⟩
  intro D u f x p h θ hp hh hθ hθ' S V ho hd hx hv hf he
  obtain ⟨hval,hmin,_⟩ := interiorCut_minimum hp h
  obtain ⟨L,c,_,_,hout,hball,hl,hu,_⟩ := hn S V f ho hd hv hf he x hx
    (fun y hy => hmin y hy.1)
  obtain ⟨hz,hi,hs⟩ := section_chart_at_minimum L c hx hball hout
  have hxV : V x = -h := hval
  rw [hxV,neg_neg] at hl hu
  exact ⟨L,hz,section_nested_ball L hθ hθ' hx hp hv.1 hi,
    image_mono (interiorCut_mono (mul_le_of_le_one_right hh.le hθ')),hs,hl,hu⟩
end P21481
