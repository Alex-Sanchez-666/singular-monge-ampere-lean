import P21481.SectionNormalization
import P21481.SectionChartHolder
import P21481.SectionUniformVolume
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}

variable [Nontrivial E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem section_minimum_contraction (ha : 0 < a) (hb : 0 < b) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
    ∀ (D : Set E) (u f : E → ℝ), IsOpen D → Bornology.IsBounded D →
      ZeroBoundaryConvex D u → (∀ y ∈ D, a ≤ f y ∧ f y ≤ b) →
      (∀ A ⊆ D, MeasurableSet A →
        μ (slopeImage D u A) = ∫⁻ y in A, ENNReal.ofReal (f y) ∂μ) →
      ∀ x ∈ D, (∀ y ∈ D, u x ≤ u y) → ∀ r : ℝ, D ⊆ ball x r →
        ∀ y ∈ D, u y - u x < θ * (-u x) → y ∈ ball x (r/2) := by
  obtain ⟨m,M,δ,_,hM,hδ,hn⟩ := section_normalization μ ha b
  let d := (Module.finrank ℝ E:ℝ)
  let ε := min (δ/2) (1/8)
  have hε : 0 < ε := by unfold ε; positivity
  have heδ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  obtain ⟨k,hk,hsep⟩ := section_uniform_separation μ ha hb hε heδ
    (show 0 < 2*d+1 by unfold d; positivity)
  let θ := min (1/2) (k/M)
  have hθ : 0 < θ := by unfold θ; positivity
  refine ⟨θ,hθ,(min_le_left _ _).trans_lt (by norm_num),?_⟩
  intro S v g ho hd hu hf hm w hw hmin R hS y hy hgap
  obtain ⟨L,c,hop,hi,hout,hball,_,hupper,hV,hf',hm'⟩ :=
    hn S v g ho hd hu hf hm w hw hmin
  let T := cutChart L c
  let t := volumeFactor L ^ (2/d)
  let V := fun z => t * v (T.symm z)
  have ht : 0 < t := by have := volumeFactor_pos L; unfold t; positivity
  have hval (z : E) : V (T z) = t * v z := by unfold V; rw [T.symm_apply_apply]
  have hTw : T w ∈ T '' S := mem_image_of_mem _ hw
  have hTy : T y ∈ T '' S := mem_image_of_mem _ hy
  have hs : T '' S ⊆ ball (T w) (2*d+1) := by
    intro z hz
    rw [mem_ball]
    have h1 : dist z 0 ≤ d := mem_closedBall.mp (hout hz)
    have h2 : dist (T w) 0 ≤ d := mem_closedBall.mp (hout hTw)
    linarith [dist_triangle_right z (T w) 0]
  have hp : (0:E) ∈ slopes (T '' S) V (T w) := by
    rintro _ ⟨z,hz,rfl⟩
    rw [inner_zero_left,add_zero,hval,hval]
    exact mul_le_mul_of_nonneg_left (hmin z hz) ht.le
  have hsmall : dist (T y) (T w) < ε := by
    by_contra! h
    have hh := hsep (T w) _ V (fun z => g (T.symm z)) hop hball hs hV hf' hm' 0 hp _ hTy h
    rw [inner_zero_left,sub_zero,hval,hval] at hh
    have h1 : t * (-v w) ≤ M := hupper
    have h2 : θ*M ≤ k := (le_div_iff₀ hM).mp (min_le_right _ _)
    linarith [mul_lt_mul_of_pos_left hgap ht,mul_le_mul_of_nonneg_left h1 hθ.le]
  have hcon := section_chart_contraction L c hi hS (T y) (T w)
  change ‖T.symm (T y) - T.symm (T w)‖ ≤ _ at hcon
  rw [T.symm_apply_apply,T.symm_apply_apply,← dist_eq_norm,← dist_eq_norm] at hcon
  have hR := (dist_nonneg.trans_lt (mem_ball.mp (hS hw)))
  rw [mem_ball]
  linarith [mul_lt_mul_of_pos_left (hsmall.trans_le (min_le_right _ _)) hR]
end P21481
