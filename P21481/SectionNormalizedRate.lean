import P21481.SectionFrozenRate
import P21481.SectionPairTransport
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem section_normalized_rate (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (hR : 0 < R) :
    ∃ θ δ ρ m M : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < δ ∧ 0 < ρ ∧ 0 < m ∧ 0 < M ∧
    ∀ H : ℝ, 0 ≤ H → ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (z : E) (D : Set E) (u f : E → ℝ), IsOpen D → ball z s ⊆ D → D ⊆ ball z R →
      ZeroBoundaryConvex D u → (∀ y ∈ D, a ≤ f y ∧ f y ≤ b) →
      (∀ A ⊆ D, MeasurableSet A →
        μ (slopeImage D u A) = ∫⁻ y in A, ENNReal.ofReal (f y) ∂μ) →
      (∀ y ∈ D, ∀ x ∈ D, |f y - f x| ≤ H * Real.sqrt ‖y-x‖) →
      ∀ x ∈ ball z (s/2), ∀ p ∈ slopes D u x, ∀ h : ℝ, 0 < h → h ≤ δ →
        ∃ w : ℕ → E → ℝ, ∀ i : ℕ, N ≤ i →
          FrozenSectionPair μ x (interiorCut D u x p (h * θ^i))
            (interiorCut D u x p (h * θ^(i+1))) (w i) (w (i+1)) (f x)
            (h * θ^i) (h * θ^(i+1)) ρ m M (C * Real.sqrt (1/2)^i) := by
  obtain ⟨θ,δ,hθ,hθ',hδ,hseq⟩ := section_frozen_rate μ ha hb hs hR
  obtain ⟨m,M,ρ,hm,hM,hρ,hgeom⟩ := section_pair_geometry μ ha b
  obtain ⟨ε,hε,hcut⟩ := section_uniform_cut μ (s:=s) ha hb (by positivity : 0 < s/4)
    (by linarith) hR
  refine ⟨θ,min δ ε,θ*ρ,m,M,hθ,hθ',lt_min hδ hε,by positivity,hm,hM,?_⟩
  intro H hH
  obtain ⟨N,C,hN⟩ := hseq H hH
  refine ⟨N,|C| * M,by positivity,?_⟩
  intro z D u f ho hi hout hu hf hmass hmod x hx p hp h hh hh'
  have hxD := hi (ball_subset_ball (by linarith : s/2 ≤ s) hx)
  obtain ⟨w,hw⟩ := hN z D u f ho hi hout hu hf hmass hmod x hx p hp h hh
    (le_min_iff.mp hh').1
  have hcuts (i : ℕ) := hcut z D u f ho hi hout hu hf hmass x hx p hp (h * θ^i)
    (by positivity) ((mul_le_of_le_one_right hh.le (pow_le_one₀ hθ.le hθ'.le)).trans
      (le_min_iff.mp hh').2)
  refine ⟨w,?_⟩
  intro i hni
  obtain ⟨hv,_,hvM,herr⟩ := hw i
  obtain ⟨hv',_,hvM',_⟩ := hw (i+1)
  obtain ⟨hop,hxS,hd,_,hV,hVM⟩ := hcuts i
  have he : |C| * M * Real.sqrt (1/2)^i = |C * Real.sqrt (1/2)^i| * M := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (1/2)^i)]
    ring
  rw [he]
  refine section_pair_transport μ (by positivity) (ha.trans_le (hf x hxD).1)
    hop (hcuts (i+1)).1 hv hv' hvM hvM' (herr hni) ?_
  rw [pow_succ,← mul_assoc]
  exact hgeom D u f x p (h * θ^i) θ hp (by positivity) hθ hθ'.le hop
    (isBounded_ball.subset (subset_closure.trans hd)) hxS hV (fun y hy => hf y hy.1) hVM
end P21481
