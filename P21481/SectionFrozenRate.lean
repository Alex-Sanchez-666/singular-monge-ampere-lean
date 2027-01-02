import P21481.SectionFrozenSequence
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem section_error_geometric (a H : ℝ) (hs : 0 < s) (i : ℕ) :
    sectionError a H s i = (H * Real.sqrt (s/4) / a) * Real.sqrt (1/2)^i := by
  unfold sectionError
  have hp : Real.sqrt ((1/2:ℝ)^i) = Real.sqrt (1/2)^i := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]
  rw [Real.sqrt_mul (by positivity : 0 ≤ s/4),hp]
  ring

theorem section_frozen_rate (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (hR : 0 < R) :
    ∃ θ δ : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < δ ∧
    ∀ H : ℝ, 0 ≤ H → ∃ N : ℕ, ∃ C : ℝ,
    ∀ (z : E) (D : Set E) (u f : E → ℝ), IsOpen D → ball z s ⊆ D → D ⊆ ball z R →
      ZeroBoundaryConvex D u → (∀ y ∈ D, a ≤ f y ∧ f y ≤ b) →
      (∀ A ⊆ D, MeasurableSet A →
        μ (slopeImage D u A) = ∫⁻ y in A, ENNReal.ofReal (f y) ∂μ) →
      (∀ y ∈ D, ∀ x ∈ D, |f y - f x| ≤ H * Real.sqrt ‖y-x‖) →
      ∀ x ∈ ball z (s/2), ∀ p ∈ slopes D u x, ∀ h : ℝ, 0 < h → h ≤ δ →
        ∃ w : ℕ → E → ℝ, ∀ i : ℕ,
          let t := h * θ^i
          let S := interiorCut D u x p t
          ZeroBoundaryConvex S (w i) ∧ StrictConvexOn ℝ S (w i) ∧
          (∀ A ⊆ S, MeasurableSet A →
            μ (slopeImage S (w i) A) = ENNReal.ofReal (f x) * μ A) ∧
          (N ≤ i → ∀ y ∈ interiorCut D u x p (h * θ^(i+1)),
            |(w i y + t) - (w (i+1) y + h * θ^(i+1))| ≤ C * Real.sqrt (1/2)^i * t) := by
  obtain ⟨θ,δ,hθ,hθ',hδ,hseq⟩ := section_frozen_sequence μ ha hb hs hR
  refine ⟨θ,δ,hθ,hθ',hδ,?_⟩
  intro H hH
  obtain ⟨N,hN⟩ := hseq H hH
  let K := H * Real.sqrt (s/4) / a
  refine ⟨N,2*K + 2*K*Real.sqrt (1/2)*θ,?_⟩
  intro z D u f ho hi he hu hf hm hmod x hx p hp h hh hh'
  obtain ⟨w,hw⟩ := hN z D u f ho hi he hu hf hm hmod x hx p hp h hh hh'
  refine ⟨w,?_⟩
  intro i t S
  obtain ⟨_,_,hv,hstrict,hma,herr⟩ := hw i
  refine ⟨hv,hstrict,hma,?_⟩
  intro hni y hy
  have hstep : h * θ^(i+1) = t * θ := by rw [pow_succ,← mul_assoc]
  have ht : 0 < t := by unfold t; positivity
  have hle : h * θ^(i+1) ≤ t := hstep.le.trans (mul_le_of_le_one_right ht.le hθ'.le)
  have h1 := abs_le.mp (herr hni y (interiorCut_mono hle hy))
  have h2 := abs_le.mp ((hw (i+1)).2.2.2.2.2 (Nat.le.step hni) y hy)
  unfold sectionTilt at h1 h2
  rw [hstep] at h2 ⊢
  unfold t at h2 ⊢
  rw [section_error_geometric a H hs] at h1
  rw [section_error_geometric a H hs,pow_succ (Real.sqrt (1/2))] at h2
  unfold K
  rw [abs_le]
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]
end P21481
