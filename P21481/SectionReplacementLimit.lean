import P21481.SectionOriginalModel
import P21481.SectionRelativeTail
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem section_replacement_limit (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (hR : 0 < R) :
    ∃ θ δ ρ : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < δ ∧ 0 < ρ ∧
    ∀ B κ : ℝ, 0 ≤ B → 0 < κ → FrozenHessianBounds μ a b ρ B κ →
    ∀ H : ℝ, 0 ≤ H → ∃ N : ℕ, ∃ e : ℕ → ℝ, Summable e ∧
    ∀ (z : E) (D : Set E) (u f : E → ℝ), IsOpen D → ball z s ⊆ D → D ⊆ ball z R →
      ZeroBoundaryConvex D u → (∀ y ∈ D, a ≤ f y ∧ f y ≤ b) →
      (∀ A ⊆ D, MeasurableSet A →
        μ (slopeImage D u A) = ∫⁻ y in A, ENNReal.ofReal (f y) ∂μ) →
      (∀ y ∈ D, ∀ x ∈ D, |f y - f x| ≤ H * Real.sqrt ‖y-x‖) →
      ∀ x ∈ ball z (s/2), ∀ p ∈ slopes D u x, ∀ h : ℝ, 0 < h → h ≤ δ →
        ∃ (w : ℕ → E → ℝ) (P : E →L[ℝ] E),
          let J := fun i => fderiv ℝ (gradient (w i)) x
          (∀ i, N ≤ i → FrozenSectionModel μ (interiorCut D u x p (h * θ^i)) (w i) (f x) ∧
            ContDiffAt ℝ 2 (w i) x ∧ ‖J i - J (i+1)‖ ≤ e i * ‖J i‖) ∧
          Tendsto J atTop (𝓝 P) ∧ ∀ n,
            dist (J (n+N)) P ≤ ∑' j, |e (n+j+N)| *
              (Real.exp (∑' i, |e (i+N)|) * ‖J N‖) := by
  obtain ⟨θ,δ,ρ,m,M,hθ,hθ',hδ,hρ,_,_,hseq⟩ := section_summable_quotients μ ha hb hs hR
  refine ⟨θ,δ,ρ,hθ,hθ',hδ,hρ,?_⟩
  intro B κ hB hk hreg H hH
  obtain ⟨N,d,_,hd,hN⟩ := hseq H hH
  let e := fun i => (d i + 2*(2*B)*sectionStep ρ i)/κ
  have he : Summable e := (hd (2*B)).div_const κ
  refine ⟨N,e,he,?_⟩
  intro z D u f ho hi hout hu hf hmass hmod x hx p hp h hh hh'
  obtain ⟨w,hw⟩ := hN z D u f ho hi hout hu hf hmass hmod x hx p hp h hh hh'
  let J := fun i => fderiv ℝ (gradient (w i)) x
  have hfx := hf x (hi (ball_subset_ball (by linarith : s/2 ≤ s) hx))
  have hstep (i : ℕ) (hni : N ≤ i) := section_original_increment μ hB hk hreg
    hfx.1 hfx.2 (section_step_inside hρ i).1
    (show sectionStep ρ i ≤ ρ/2 from mul_le_of_le_one_right (half_pos hρ).le
      (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num))) (hw i hni)
  have hdiff : ∀ i, N ≤ i → ‖J i - J (i+1)‖ ≤ e i * ‖J i‖ :=
    fun i hi => (hstep i hi).2.2
  obtain ⟨P,hP,hbound⟩ := section_relative_tail he hdiff
  refine ⟨w,P,?_,hP,hbound⟩
  intro i hni
  exact ⟨section_original_model μ (isBounded_ball.subset
    (show interiorCut D u x p (h * θ^i) ⊆ ball z R from fun _ hy => hout hy.1))
    (ha.trans_le hfx.1) (hw i hni),(hstep i hni).1,hdiff i hni⟩
end P21481
