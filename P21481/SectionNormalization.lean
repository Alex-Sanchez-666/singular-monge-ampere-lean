import P21481.SectionNormalMinimum
import P21481.SectionJohnChart
import P21481.SectionChartDensity
import P21481.CutNormalization
import P21481.JohnCoordinates
import P21481.SectionUniformCut
import P21481.SectionUniformInner
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem section_normalization [Nontrivial E] (ha : 0 < a) (b : ℝ) :
    ∃ m M δ : ℝ, 0 < m ∧ 0 < M ∧ 0 < δ ∧
    ∀ (D : Set E) (u f : E → ℝ), IsOpen D → Bornology.IsBounded D →
      ZeroBoundaryConvex D u → (∀ y ∈ D, a ≤ f y ∧ f y ≤ b) →
      (∀ A ⊆ D, MeasurableSet A →
        μ (slopeImage D u A) = ∫⁻ y in A, ENNReal.ofReal (f y) ∂μ) →
      ∀ x ∈ D, (∀ y ∈ D, u x ≤ u y) →
      ∃ (L : E ≃ₗ[ℝ] E) (c : E),
        let T := cutChart L c
        let t := volumeFactor L ^ (2/(Module.finrank ℝ E:ℝ))
        let V := fun y => t * u (T.symm y)
        let S := T '' D
        IsOpen S ∧ ball (0:E) 1 ⊆ S ∧ S ⊆ closedBall 0 (Module.finrank ℝ E:ℝ) ∧
        ball (T x) δ ⊆ S ∧ m ≤ t * (-u x) ∧ t * (-u x) ≤ M ∧
        ZeroBoundaryConvex S V ∧ (∀ y ∈ S, a ≤ f (T.symm y) ∧ f (T.symm y) ≤ b) ∧
        ∀ A ⊆ S, MeasurableSet A →
          μ (slopeImage S V A) = ∫⁻ y in A, ENNReal.ofReal (f (T.symm y)) ∂μ := by
  let d := (Module.finrank ℝ E:ℝ)
  obtain ⟨m,M,δ,hm,hM,hδ,hbound⟩ :=
    section_normal_minimum μ ha b (by unfold d; positivity : 0 < d+1)
  refine ⟨m,M,δ,hm,hM,hδ,?_⟩
  intro U v g ho hd hv hg he w hw hmin
  obtain ⟨L,c,hi,hout⟩ := section_john_chart ho hd hv.1.1 hw
  refine ⟨L,c,?_⟩
  intro T t V S
  have ht : 0 < t := by
    have := volumeFactor_pos L
    unfold t
    positivity
  have hop : IsOpen S := T.isOpenMap U ho
  have hV := section_chart_trace L c hv ht
  have hρ : ∀ y ∈ S, a ≤ g (T.symm y) ∧ g (T.symm y) ≤ b := by
    rintro _ ⟨y,hy,rfl⟩
    simpa using hg y hy
  have hmass := section_chart_density μ L c he
  have hlow : ∀ y ∈ S, V (T w) ≤ V y := by
    rintro _ ⟨y,hy,rfl⟩
    unfold V
    rw [T.symm_apply_apply,T.symm_apply_apply]
    exact mul_le_mul_of_nonneg_left (hmin y hy) ht.le
  obtain ⟨hl,hu,hr⟩ := hbound S V (fun y => g (T.symm y)) hop hi
    (hout.trans (closedBall_subset_ball (by unfold d; linarith))) hV hρ hmass
    (T w) (mem_image_of_mem T hw) hlow
  unfold V at hl hu
  rw [T.symm_apply_apply,← mul_neg] at hl hu
  exact ⟨hop,hi,hout,hr,hl,hu,hV,hρ,hmass⟩
end P21481
