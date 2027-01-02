import P21481.SectionIdentifyLimit
import P21481.SectionGradientDerivative
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem section_hessian_limit (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (hR : 0 < R) :
    ∃ θ δ ρ r : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < δ ∧ 0 < ρ ∧ 0 < r ∧
    ∀ B C : ℝ, 0 ≤ B → 0 ≤ C → FrozenOscillation μ a b ρ B → FrozenOscillation μ a b r C →
    ∀ H : ℝ, 0 ≤ H → ∃ N : ℕ, ∃ e : ℕ → ℝ, Summable e ∧
    ∀ (z : E) (D : Set E) (u f : E → ℝ), IsOpen D → ball z s ⊆ D → D ⊆ ball z R →
      ZeroBoundaryConvex D u → (∀ y ∈ D, a ≤ f y ∧ f y ≤ b) →
      (∀ A ⊆ D, MeasurableSet A →
        μ (slopeImage D u A) = ∫⁻ y in A, ENNReal.ofReal (f y) ∂μ) →
      (∀ y ∈ D, ∀ x ∈ D, |f y - f x| ≤ H * Real.sqrt ‖y-x‖) →
      ∀ x ∈ ball z (s/2), ∀ p ∈ slopes D u x, ∀ h : ℝ, 0 < h → h ≤ δ →
        ∃ w : ℕ → E → ℝ,
          let P := fderiv ℝ (gradient u) x
          let J := fun i => fderiv ℝ (gradient (w i)) x
          (∀ i, N ≤ i → FrozenSectionModel μ (interiorCut D u x p (h * θ^i)) (w i) (f x) ∧
            ContDiffAt ℝ 2 (w i) x ∧ ‖J i - J (i+1)‖ ≤ e i * ‖J i‖) ∧
          DifferentiableAt ℝ u x ∧ gradient u x = p ∧ HasFDerivAt (gradient u) P x ∧
          SecondExpansion u x p P ∧ P.det = f x ∧ P.IsSymmetric ∧
          (∀ y, f x / (‖P‖+1)^(Module.finrank ℝ E - 1) * ‖y‖^2 ≤ ⟪P y,y⟫) ∧
          (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ y ∈ interiorCut D u x p (h * θ^i),
            |sectionTilt u p (u x - ⟪p,x⟫ + h * θ^i) y - w i y| ≤ ε*(h * θ^i)) ∧
          Tendsto J atTop (𝓝 P) ∧ ∀ n,
            dist (J (n+N)) P ≤ ∑' j, |e (n+j+N)| *
              (Real.exp (∑' i, |e (i+N)|) * ‖J N‖) := by
  obtain ⟨θ,δ,ρ,r,hθ,hθ',hδ,hρ,hr,hseq⟩ := section_identify_limit μ ha hb hs hR
  refine ⟨θ,δ,ρ,r,hθ,hθ',hδ,hρ,hr,?_⟩
  intro B C hB hC hbnd hcnd H hH
  obtain ⟨N,e,he,hN⟩ := hseq B C hB hC hbnd hcnd H hH
  refine ⟨N,e,he,?_⟩
  intro z D u f ho hi hout hu hf hm hmod x hx p hp h hh hh'
  have hlocal := hN z D u f ho hi hout hu hf hm hmod
  have hexp (y : E) (hy : y ∈ ball z (s/2)) (q : E) (hq : q ∈ slopes D u y) :
      ∃ Q, SecondExpansion u y q Q := by
    obtain ⟨_,Q,_,hQ,_⟩ := hlocal y hy q hq δ hδ le_rfl
    exact ⟨Q,hQ⟩
  obtain ⟨w,P,hw,hP,htail⟩ := hlocal x hx p hp h hh hh'
  have hsub := (ball_subset_ball (by linarith : s/2 ≤ s)).trans hi
  obtain ⟨hd,hg,hj⟩ := section_gradient_derivative ho hu.1 isOpen_ball hsub hexp hx hp hP
  have heq := hj.fderiv
  subst P
  exact ⟨w,hw,hd,hg,hj,hP,htail⟩
end P21481
