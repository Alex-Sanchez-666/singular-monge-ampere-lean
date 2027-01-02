import P21481.SectionMinimumContraction
import P21481.InteriorCut
import P21481.SectionNormalization
import P21481.SectionChartHolder
import P21481.SectionUniformVolume
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem section_geometric_decay (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (hR : 0 < R) :
    ∃ θ δ : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < δ ∧
    ∀ (z : E) (D : Set E) (u f : E → ℝ), IsOpen D → ball z s ⊆ D → D ⊆ ball z R →
      ZeroBoundaryConvex D u → (∀ y ∈ D, a ≤ f y ∧ f y ≤ b) →
      (∀ A ⊆ D, MeasurableSet A →
        μ (slopeImage D u A) = ∫⁻ y in A, ENNReal.ofReal (f y) ∂μ) →
      ∀ x ∈ ball z (s/2), ∀ p ∈ slopes D u x, ∀ h : ℝ, 0 < h → h ≤ δ →
        ∀ n : ℕ, interiorCut D u x p (h * θ^n) ⊆ ball x (s/4 * (1/2:ℝ)^n) := by
  obtain ⟨θ,hθ,hθ',hcontract⟩ := section_minimum_contraction μ ha hb
  obtain ⟨δ,hδ,hcut⟩ := section_uniform_cut μ (s:=s) ha hb (by positivity : 0 < s/4)
    (by linarith) hR
  refine ⟨θ,δ,hθ,hθ',hδ,?_⟩
  intro w S v g ho hi he hu hf hm y hy q hq t ht ht' n
  have cut := hcut w S v g ho hi he hu hf hm y hy q hq
  induction n with
  | zero =>
    simp only [pow_zero,mul_one]
    exact subset_closure.trans (cut t ht ht').2.2.1
  | succ n ih =>
    let l := t * θ^n
    have hl : 0 < l := by unfold l; positivity
    have hl' : l ≤ δ := (mul_le_of_le_one_right ht.le
      (pow_le_one₀ hθ.le hθ'.le)).trans ht'
    obtain ⟨hop,hys,_,hcl,hv,hma⟩ := cut l hl hl'
    have hsub : interiorCut S v y q l ⊆ S := subset_closure.trans hcl
    obtain ⟨hval,hmin,hgap⟩ := interiorCut_minimum hq l
    intro z hz
    rw [pow_succ,← mul_assoc] at hz
    have hz' := interiorCut_mono (show l*θ ≤ l from mul_le_of_le_one_right hl.le hθ'.le) hz
    have h := hcontract (interiorCut S v y q l) _ g hop
      (isBounded_ball.subset ih) hv (fun j hj => hf j (hsub hj)) hma y hys
      (fun j hj => hmin j (hsub hj)) _ ih z hz' (by
        rw [hval,neg_neg, mul_comm θ]
        have heq := hgap z
        rw [hval] at heq
        rw [heq]
        exact hz.2)
    rw [pow_succ,← mul_assoc,← div_eq_mul_one_div]
    exact h
end P21481
