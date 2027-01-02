import P21481.SectionStep
import P21481.SectionQuadraticControl
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace P21481
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D A : Set E} {u f : E → ℝ} {x z p : E} {h r s R a b : ℝ}


noncomputable def sectionQuotient (u : E → ℝ) (q : ℝ) (y : E) :=
  (u (q • y) + u (-(q • y)) - 2*u 0)/q^2

omit [FiniteDimensional ℝ E] in
theorem section_quotient_error {v : E → ℝ} {c d e q : ℝ}
    (he : ∀ y ∈ ball (0:E) r, |(u y + c) - (v y + d)| ≤ e)
    (hq : 0 < q) (hr : q < r) (hy : ‖x‖ = 1) :
    |sectionQuotient u q x - sectionQuotient v q x| ≤ 4*e/q^2 := by
  have hm : q • x ∈ ball (0:E) r := by
    rwa [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hq,hy,mul_one]
  unfold sectionQuotient
  rw [← sub_div,abs_div,abs_of_pos (sq_pos_of_pos hq)]
  exact div_le_div_of_nonneg_right (section_symmetric_error he hm) (sq_nonneg _)

variable [MeasurableSpace E] (μ : Measure E)

def SectionQuotientPair (x : E) (D A : Set E) (u v : E → ℝ)
    (k h r m M q e : ℝ) : Prop :=
  ∃ L : E ≃ₗ[ℝ] E,
    let T := cutChart L (-L x)
    let d := (Module.finrank ℝ E:ℝ)
    let t := volumeFactor L ^ (2/d)
    let U := fun y => t * u (T.symm y)
    let V := fun y => t * v (T.symm y)
    T x = 0 ∧ ball (0:E) r ⊆ T '' A ∧ T '' A ⊆ T '' D ∧ T '' D ⊆ ball 0 (2*d+1) ∧
    m ≤ t*h ∧ t*h ≤ M ∧ FrozenSectionModel μ (T '' D) U k ∧
    FrozenSectionModel μ (T '' A) V k ∧
    (∀ y : E, ‖y‖ = 1 → |sectionQuotient U q y - sectionQuotient V q y| ≤ e) ∧
    ∀ B : ℝ, 0 ≤ B → ∀ P Q : E →L[ℝ] E, SectionQuadraticTest U P B q →
      SectionQuadraticTest V Q B q → ‖P-Q‖ ≤ e + 2*B*q

theorem section_to_quotient_pair {v : E → ℝ} {k l m M q e : ℝ} (hq : 0 < q) (hr : q < r)
    (hp : FrozenSectionPair μ x D A u v k h l r m M e) :
    SectionQuotientPair μ x D A u v k h r m M q (4*e/q^2) := by
  obtain ⟨L,hz,hi,hs,hd,hl,hh,hu,hv,he⟩ := hp
  refine ⟨L,hz,hi,hs,hd,hl,hh,hu,hv,?_⟩
  have hb := fun y (hy : y ∈ ball (0:E) r) => he y (hi hy)
  exact ⟨fun _ hy => section_quotient_error hb hq hr hy,
    fun _ hB _ _ => section_quadratic_control hb hB hq hr⟩
end P21481
