import P21481.SectionLimitElliptic
import P21481.SectionFrozenAccuracy
import P21481.SectionEllipticityOfOscillation
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem section_elliptic_limit (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (hR : 0 < R) :
    ∃ θ δ ρ : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < δ ∧ 0 < ρ ∧
    ∀ B : ℝ, 0 ≤ B → FrozenOscillation μ a b ρ B →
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
          P.det = f x ∧ P.IsSymmetric ∧
          (∀ y, f x / (‖P‖+1)^(Module.finrank ℝ E - 1) * ‖y‖^2 ≤ ⟪P y,y⟫) ∧
          (∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ y ∈ interiorCut D u x p (h * θ^i),
            |sectionTilt u p (u x - ⟪p,x⟫ + h * θ^i) y - w i y| ≤ ε*(h * θ^i)) ∧
          Tendsto J atTop (𝓝 P) ∧ ∀ n,
            dist (J (n+N)) P ≤ ∑' j, |e (n+j+N)| *
              (Real.exp (∑' i, |e (i+N)|) * ‖J N‖) := by
  obtain ⟨θ,δ,ρ,hθ,hθ',hδ,hρ,hseq⟩ := section_replacement_limit μ ha hb hs hR
  refine ⟨θ,δ,ρ,hθ,hθ',hδ,hρ,?_⟩
  intro B hB hosc H hH
  obtain ⟨κ,hκ,hreg⟩ := section_ellipticity_of_oscillation μ ha b hρ hB
  obtain ⟨N,e,he,hN⟩ := hseq B κ hB hκ (hreg hosc) H hH
  refine ⟨N,e,he,?_⟩
  intro z D u f ho hi hout hu hf hm hmod x hx p hp h hh hh'
  obtain ⟨w,P,hw,ht,htail⟩ := hN z D u f ho hi hout hu hf hm hmod x hx p hp h hh hh'
  have hxD := hi (ball_subset_ball (by linarith : s/2 ≤ s) hx)
  have hk := ha.trans_le (hf x hxD).1
  obtain ⟨hdet,hsym,hlow⟩ := section_limit_elliptic μ (x:=x)
    (S:=fun i => interiorCut D u x p (h * θ^i)) (w:=w) hk (by
      filter_upwards [eventually_ge_atTop N] with i hni
      refine ⟨(hw i hni).1,⟨hxD,?_⟩,(hw i hni).2.1⟩
      simpa using (show 0 < h * θ^i by positivity)) ht
  refine ⟨w,P,hw,hdet,hsym,hlow,?_,ht,htail⟩
  intro ε hε
  obtain ⟨d,hd,hacc⟩ := section_frozen_accuracy μ ha hb hs hR hH hε
  have hhlim : Tendsto (fun i : ℕ => h * θ^i) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ').const_mul h
  filter_upwards [eventually_ge_atTop N,hhlim.eventually (ge_mem_nhds hd)] with i hni hle
  exact hacc z D u f ho hi hout hu hf hm hmod x hx p hp _ (by positivity) hle _ (hw i hni).1
end P21481
