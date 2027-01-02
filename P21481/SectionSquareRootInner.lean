import P21481.SectionEllipticityOfOscillation
import P21481.SectionChartDistortion
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]


theorem section_square_root_inner (ha : 0 < a) (b : ℝ) :
    ∃ r > (0:ℝ), ∀ B : ℝ, 0 ≤ B → FrozenOscillation μ a b r B →
      ∀ K : ℝ, 0 < K → ∃ c > (0:ℝ),
      ∀ (D : Set E) (u f : E → ℝ) (x p : E) (h : ℝ), p ∈ slopes D u x → 0 < h →
      let S := interiorCut D u x p h
      let V := sectionTilt u p (u x - ⟪p,x⟫ + h)
      IsOpen S → Bornology.IsBounded S → x ∈ S → ZeroBoundaryConvex S V →
      (∀ y ∈ S, a ≤ f y ∧ f y ≤ b) →
      (∀ A ⊆ S, MeasurableSet A →
        μ (slopeImage S V A) = ∫⁻ y in A, ENNReal.ofReal (f y) ∂μ) →
      ∀ w : E → ℝ, FrozenSectionModel μ S w (f x) →
        ‖fderiv ℝ (gradient w) x‖ ≤ K → ball x (c * Real.sqrt h) ⊆ S := by
  obtain ⟨m,M,r,_,hM,hr,hchart⟩ := section_pair_geometry μ ha b
  refine ⟨r,hr,?_⟩
  intro B hB hosc K hK
  obtain ⟨κ,hκ,hreg⟩ := section_ellipticity_of_oscillation μ ha b hr hB
  obtain ⟨c,hc,hsmall⟩ := section_distortion_radius hκ hM hK hr
  refine ⟨c,hc,?_⟩
  intro D u f x p h hp hh S V ho hd hx hv hf hm w hw hJ
  obtain ⟨L,hz,hi,_,hout,_,htM⟩ := hchart D u f x p h 1 hp hh one_pos le_rfl
    ho hd hx hv hf hm
  rw [one_mul,mul_one] at hi
  let T := cutChart L (-L x)
  let t := volumeFactor L ^ (2/(Module.finrank ℝ E:ℝ))
  have ht : 0 < t := by have := volumeFactor_pos L; unfold t; positivity
  have hk := hf x hx
  have hU := section_frozen_chart μ L (-L x) (ha.trans_le hk.1) ho hw.2.1
    (isBounded_ball.subset hout) hw.2.2.2
  obtain ⟨hctrl,hl⟩ := hreg hosc _ _ _ hk.1 hk.2 hi hout hU
  have h0 := (hctrl (r/2) (half_pos hr) le_rfl).1 0 (mem_closedBall_self (half_pos hr).le)
  have hj := (section_pull_hessian L (u:=w) ht hz h0).2
  intro y hy
  have hbound := section_chart_distortion L ht hh htM hj hl hJ (y-x)
  have hty : T y ∈ ball (0:E) r := by
    rw [mem_ball_zero_iff,show T y = L (y-x) by rw [map_sub,sub_eq_add_neg]; rfl]
    exact hsmall h ‖y-x‖ _ hh (norm_nonneg _) (by rw [← dist_eq_norm]; exact mem_ball.mp hy) hbound
  obtain ⟨z,hzS,hzy⟩ := hi hty
  exact T.injective hzy ▸ hzS
end P21481
